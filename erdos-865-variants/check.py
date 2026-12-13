#!/usr/bin/env python3
"""Exact finite controls. These do not replace the general Lean proofs."""
from functools import lru_cache
from itertools import combinations
import json

def require(condition, message):
    if not condition:
        raise AssertionError(message)

def has_configuration(ambient, k, vertices=None):
    ambient = frozenset(ambient)
    values = sorted(ambient if vertices is None else vertices)
    if k == 0:
        return True
    if len(values) < k:
        return False
    adjacency = [sum(1 << j for j, y in enumerate(values)
                     if j > i and x + y in ambient)
                 for i, x in enumerate(values)]
    def search(mask, remaining):
        if remaining == 0:
            return True
        while mask.bit_count() >= remaining:
            bit = mask & -mask
            mask ^= bit
            if search(mask & adjacency[bit.bit_length() - 1], remaining - 1):
                return True
        return False
    return search((1 << len(values)) - 1, k)

@lru_cache(None)
def extremal(n, k):
    best = 0
    for mask in range(1 << n):
        if mask.bit_count() <= best:
            continue
        a = {i + 1 for i in range(n) if mask >> i & 1}
        if not has_configuration(a, k):
            best = len(a)
    return best

def degree_certificate(vertices, holes):
    remaining = set(vertices)
    cap = (len(holes) + 1) // 2
    largest_degree = 0
    while remaining:
        lo, hi = min(remaining), max(remaining)
        dlo = sum(x != lo and x + lo in holes for x in remaining)
        dhi = sum(x != hi and x + hi in holes for x in remaining)
        require(dlo + dhi <= len(holes) + 1,
                ("extreme degree sum", sorted(remaining), sorted(holes), dlo, dhi))
        chosen, degree = (lo, dlo) if dlo <= dhi else (hi, dhi)
        require(degree <= cap, ("degeneracy", sorted(remaining), sorted(holes)))
        largest_degree = max(largest_degree, degree)
        remaining.remove(chosen)
    return largest_degree

def verify_free_case(a, m, k):
    q = m // 2
    upper = set(range(m + 1, 2 * m + 1))
    holes = upper - a
    h = len(holes)
    middle = {x for x in a if q < x <= m}
    d = (h + 1) // 2
    degree_certificate(middle, holes)
    require(len(middle) <= (k - 1) * (d + 1),
            ("middle capacity", m, k, sorted(a), h))
    if k * h >= m - q:
        return False
    quarter = {x for x in a if x <= q}
    require(not has_configuration(a, k - 1, quarter),
            ("first-quarter freeness", m, k, sorted(a), h))
    require(not has_configuration(quarter, k - 1),
            ("induced first-quarter freeness", m, k, sorted(a), h))
    rhs = m + extremal(q, k - 1) + (k - 1) * (d + 1)
    require(len(a) + h <= rhs, ("quarter recurrence", m, k, sorted(a), h, rhs))
    return True

def exhaustive():
    counts = {k: {"free": 0, "extension_regime": 0} for k in (3, 4, 5)}
    sets = strict_boundaries = 0
    for m in range(8):
        for mask in range(1 << (2 * m)):
            a = {i + 1 for i in range(2 * m) if mask >> i & 1}
            sets += 1
            for k in counts:
                if has_configuration(a, k):
                    continue
                counts[k]["free"] += 1
                h = m - len({x for x in a if x > m})
                if k * h == m - m // 2:
                    strict_boundaries += 1
                if verify_free_case(a, m, k):
                    counts[k]["extension_regime"] += 1
    return {"sets": sets, "by_k": counts,
            "strict_boundary_cases_excluded": strict_boundaries}

def exact_one_hole_maximum(m, k):
    upper = set(range(m + 1, 2 * m + 1))
    tested = free = 0
    best, witness = -1, None
    for hole in upper:
        fixed = upper - {hole}
        for mask in range(1 << m):
            a = fixed | {i + 1 for i in range(m) if mask >> i & 1}
            tested += 1
            if has_configuration(a, k):
                continue
            free += 1
            require(verify_free_case(a, m, k), ("one-hole test regime", m, k))
            if len(a) > best:
                best, witness = len(a), sorted(a)
    return {"N": 2 * m, "k": k, "h": 1, "tested": tested,
            "free": free, "maximum": best, "witness": witness}

def controls():
    require(has_configuration(set(range(1, 7)), 3), "positive triple")
    require(not has_configuration({1, 2, 3, 4}, 3), "negative triple")
    require(has_configuration({1, 2, 3}, 2, {1, 2}), "ambient sum membership")
    require(not has_configuration({1, 2}, 2), "sum must lie in ambient set")
    require(not has_configuration({1, 2}, 3), "vertices are distinct")
    require(not has_configuration(set(), 1), "empty boundary")
    u, holes = {1, 2}, {3}
    require(degree_certificate(u, holes) == 1, "sharp h=1 graph")
    require(1 > len(holes) // 2, "dropped-plus-one falsifier")
    for t in range(2, 18):
        u = set(range(1, t + 1))
        holes = set(range(3, 2 * t))
        require(all(x + y in holes for x, y in combinations(u, 2)),
                ("complete bad graph", t))
        require(degree_certificate(u, holes) == t - 1, ("sharp degree", t))
        require((len(holes) + 1) // 2 == t - 1, ("sharp hole count", t))
    a = set(range(4, 11))
    require(4 + 5 in a, "dropped-cutoff pair is a configuration")
    require(not any(c + 4 in a and c + 5 in a for c in a if c > 5),
            "dropped-cutoff falsifier")
    a = {1, 2, 3}
    m, k, h = 6, 3, 6
    require(not has_configuration(a, k), "dropped-budget set is triple-free")
    require(has_configuration(a, k - 1, {x for x in a if x <= m // 2}),
            "dropped-budget quarter contains a pair")
    require(k * h >= m - m // 2, "dropped-budget violates exactly the budget")
    a = {1, 2, 3, 6, 7, 9, 10}
    m, k, h = 5, 3, 1
    require(k * h == m - m // 2, "equality boundary")
    require(not has_configuration(a, k), "equality boundary is triple-free")
    require(has_configuration(a, k - 1, {1, 2}),
            "replacing strict inequality breaks quarter freeness")
    require(not any(c in a and c + 1 in a and c + 2 in a
                    for c in range(m + 1, 2 * m - 2 + 1)),
            "hole 8 blocks every boundary extension")
    a = set(range(1, 29)) - {17}
    m, k, lower = 14, 4, {1, 2, 3}
    require(k < m - m // 2, "positive extension budget")
    require(any(c in a and all(c + x in a for x in lower)
                for c in range(m + 1, 2 * m - max(lower) + 1)),
            "positive extension through one hole")
    for t in range(1, 9):
        a = (set(range(16 * t + 1, 32 * t + 1))
             | set(range(4 * t + 1, 8 * t + 1))
             | set(range(t + 1, 2 * t + 1)))
        require(len(a) == 21 * t, ("sharpness count", t))
        require(not has_configuration(a, 4), ("sharpness freeness", t))
    return {"sharp_bad_graphs": 16, "quadruple_sharpness_constructions": 8,
            "cutoff_falsifier": [4, 5, 6, 7, 8, 9, 10],
            "dropped_budget_falsifier": [1, 2, 3],
            "equality_boundary_falsifier": [1, 2, 3, 6, 7, 9, 10],
            "dropped_plus_one_falsifier": {"vertices": [1, 2], "holes": [3]}}

def main():
    report = {"controls": controls(), "exhaustive_N_le_14": exhaustive(),
              "one_hole_exact_maxima": [exact_one_hole_maximum(9, 4),
                                       exact_one_hole_maximum(10, 4),
                                       exact_one_hole_maximum(11, 5)]}
    print("PASS " + json.dumps(report, sort_keys=True))

if __name__ == "__main__":
    main()
