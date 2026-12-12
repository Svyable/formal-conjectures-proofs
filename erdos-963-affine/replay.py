"""Exact finite replay; not a proof of the universal theorem."""
from itertools import product
import json
families = pairs = small_bad = sharp_bad = permanent = finite = 0
for n in range(5):
    for coeff in product(product(range(3), repeat=2), repeat=n):
        B = sum(a for a,b in coeff)
        sums = [(sum(a for i,(a,b) in enumerate(coeff) if m>>i&1),
                 sum(b for i,(a,b) in enumerate(coeff) if m>>i&1))
                for m in range(2**n)]
        same = len(set(sums)) == len(sums)
        def inj(t):
            return len({a+t*b for a,b in sums}) == len(sums)
        families += 1
        small_bad += same and not inj(1)
        sharp_bad += same and not inj(B)
        permanent += not same
        finite += same
        for a,b in sums:
            for c,d in sums:
                pairs += 1
                for t in [B+1,B+2]:
                    assert (a+t*b == c+t*d) == (a==c and b==d)
assert (families,pairs,small_bad,sharp_bad,permanent,finite) == (7381,1727605,946,270,6308,1073)
print(json.dumps(dict(families=families, ordered_subset_pairs=pairs, heuristic_null_failures=small_bad,
                      boundary_failures=sharp_bad, permanent_collision_families=permanent,
                      pair_dissociated_families=finite),indent=2))
