"""Check the README's prescribed-resolution example, independently of Lean."""
from itertools import permutations, product


def independent(x, y, z):
    # All labels carry nonzero three-bit vectors.
    return len({x, y, z}) == 3 and x ^ y ^ z != 0


X, Y, Z = (1, 2, 4), (2, 1, 5), (5, 4, 2)
assert all(independent(*row) for row in [X, Y, Z])
good = [(p, q) for p, q in product(permutations(range(3)), repeat=2)
        if all(independent(X[i], Y[p[i]], Z[q[i]]) for i in range(3))]
assert [(''.join(map(str, p)), ''.join(map(str, q))) for p, q in good] == [
    ('012', '012'), ('012', '102'), ('021', '012'), ('210', '210')]


def columns(layout):
    p, q = layout
    return {(i, p[i], q[i]) for i in range(3)}


assert all(columns(good[0]) & columns(layout) for layout in good)
assert columns(good[1]).isdisjoint(columns(good[2]))
print("Checked 36 candidates for the prescribed-resolution example.")
