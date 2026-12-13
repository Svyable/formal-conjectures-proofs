# Erdős 865: a robust quarter recurrence

This independently written research project formalizes a finite variant of the
Erdős–Sós pairwise-sums problem. It does not claim the unrestricted k=4 result,
the all-k conjecture, or priority for its classical donor mechanisms.
Exact-head CI is the verification authority for the committed source.

## Exact statement

Let A be a subset of {1,...,2m} containing no k distinct vertices whose pairwise
sums all belong to A. Let H = {m+1,...,2m} \ A, h = |H|, q = floor(m/2).
Let F_j(t) be the maximum size of a j-configuration-free subset of {1,...,t}.
The finite extremal function is explicitly defined in Definitions.lean.

If k > 0 and k*h < m-q, then

    |A| + h <= m + F_(k-1)(q) + (k-1)*floor((h+3)/2).

For k=4, the exported consequence is

    2|A| <= 2m + 2F_3(q) + h + 9.

Compared with the earlier written recurrence, this changes the net error from
5h+3 to at most h/2+9/2, inside the stated strict-budget range. The strengthened
formula is not asserted outside that range.

## Proof from the conclusion backward

Split A into the first quarter L, the second quarter B, and upper half U.
We have |A|+h = m+|L|+|B|.

1. Every (k-1)-configuration in L extends by an upper vertex c. Candidates
   c=m+1,...,2m-q number m-q. The k constraints c in A and c+s in A each
   exclude at most h candidates. The strict budget leaves a survivor.
   Therefore |L| <= F_(k-1)(q).
2. All distinct pair sums from B lie in the upper half, so every missing pair
   sum lies in H.
3. In every nonempty subset of B, consider its minimum u and maximum v.
   Incident sum labels at either vertex are injective; the two label sets
   can overlap only at u+v. Hence deg_bad(u)+deg_bad(v) <= h+1.
   Some vertex has bad degree <= floor((h+1)/2).
4. Greedy clique extraction in the complement, valid on every induced subset,
   gives |B| <= (k-1)*(floor((h+1)/2)+1). Adding the bounds proves the formula.

## What is and is not certified

The recurrence contains no analytic input and imports no proof of the known
triple asymptotic. The mathematical corollary from Cipollini's known
F_3(t)<=5t/8+O(1) is |A|<=21(2m)/32+h/2+O(1). That literature corollary is
not an imported Lean theorem in this project.

All proof modules are built together, with warnings treated as errors.
Audit.lean prints all 20 public declarations; audit.py checks that every
requested result was emitted and that its axiom set is contained in
{propext, Classical.choice, Quot.sound}. There are no proof admissions or
native_decide steps. Exact finite controls are separate regression evidence.

Local checks before an executor outage covered the three graph-capacity and
three extreme-degree declarations. Remaining assembly must be assessed from
the exact submitted commit's CI; the local evidence does not certify a later head.

## Falsifiers

- U={1,2}, H={3}: both bad degrees are 1. Removing +1 in the degree numerator fails.
- m=5, k=3, A={1,2,3,6,7,9,10}: h=1 and kh=m-q. A is triple-free, but
  the first quarter contains an ambient pair-sum configuration {1,2}.
  Hole 8 blocks all extension candidates 6,7,8. Strictness matters.
- A={4,...,10}: the pair 4,5 cannot extend into the full upper half.
  An arbitrary lower clique cannot replace the controlled first quarter.
- Kernel-decided finite controls accompany exhaustive Python checks. Python -O
  retains all checks because failures use explicit exceptions.

## Exact remaining wall

For k=4 write delta=F_3(q)-|L|. Eliminating the remaining h/2 error would follow
from the mixed-block compensation lemma

    |B|-h <= delta+C

for an absolute constant C. This is a proposed target, not a proved theorem.
The present proof ignores cross-sums L+B. A separate argument is also required
outside 4h<m-q. Neither gap is silently transferred from the donor lemmas.

## Sources and license

- Haslegrave, Sum Index, Difference Index and Exclusive Sum Number of Graphs,
  Graphs and Combinatorics 39, 32 (2023), Theorem 4 (arXiv v3 Theorem 3.2,
  k=1): https://arxiv.org/abs/2104.06959 . The extreme-star mechanism is a donor.
- Cipollini, A sharp 5/8 bound for an Erdős–Sós pairwise-sums problem:
  https://arxiv.org/abs/2606.29361 .
- Exact FC statement at 2f313cb05af25fe66b01b2e665291b4dd89dd345:
  https://github.com/google-deepmind/formal-conjectures/blob/2f313cb05af25fe66b01b2e665291b4dd89dd345/FormalConjectures/ErdosProblems/865.lean
- The earlier #772 uniform-marginal target is a consequence of Alon–Erdős 1985
  Theorems 1 and 3, and is removed from the novelty queue:
  https://www.renyi.hu/~p_erdos/1985-07.pdf .

No external Lean proof source was copied. Apache-2.0, following this repository.
The exact recurrence was not located in the checked sources; novelty remains
unestablished. No Palomar submission is implied.

## Reproduce

Lean 4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
This self-contained research subproject uses the version actually replayed for
its core proofs, without changing other project toolchains.

    lake exe cache get
    lake build
    python3 audit.py
    python3 check.py
    python3 -O check.py
