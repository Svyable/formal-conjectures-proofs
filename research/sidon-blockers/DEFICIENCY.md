# Exact maximal Sidon ordered deficiency

Target: for every finite ambient set U of integers and inclusion-maximal strong
Sidon subset A with m=|A|>=2, let c_t count all ordered triples (a,b,c) in A^3
with a+b-c=t. Then sum_{t in U} max(2-c_t,0) <= 2m(m-1).
The interval case U=[1,N] is the stated target from PR #5. This is a complete
finite theorem statement, not the original asymptotic upper-bound question #156.

Proof: any occupied t has at least two triples by swapping the first two
entries with a distinct element. A triple blocker with unequal first entries
also has two ordered triples. An equal-first-entry blocker at an unoccupied
point has a distinct pair (a,c), providing one diagonal charge. A midpoint
blocker has both ordered pairs (a,b),(b,a), providing two charges. Each pair
belongs to only one fiber of each charge map. The total charge over both maps
is at most twice the number of ordered distinct pairs. The midpoint map rounds
odd sums down; this adds harmless charges, never removes a genuine midpoint.
Summing the pointwise deficiency yields the theorem. Summing the actual triple
counts also proves 2|U| <= m^3+2m(m-1).

Scope: finite combinatorial theorem, no new asymptotic constant or priority
claim. The previous blocker theorem is classical and attributed in its README.
The new exact-head workflow records the actual commit and checks transitive axioms.
