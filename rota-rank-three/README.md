# Two transversal partitions in rank three

Take three disjoint bases of a rank-three matroid. Call a partition of
their nine elements into three new bases a *resolution* if every new
basis meets each input basis exactly once.

**Two resolutions with no common block always exist. This is best possible.**
Every one of the three bases in the first partition differs as a set from
every one in the second. The partitions cover the same elements. The
condition rules out relabelling the columns of a single solution.

## Statements

The full statements are in [Challenge.lean](Challenge.lean), with proofs
in [Solution.lean](Solution.lean). All four names below have prefix
`RotaBasisConjecture.rota_basis_conjecture.variants`.

| Declaration | Scope |
| --- | --- |
| `rank_three_two_partitions` | For any rank-three matroid and any three disjoint input bases, choose the two resolutions jointly. No simplicity, representability or finiteness condition is imposed on the ground set. |
| `rank_three_sharp` | On nine points there are three disjoint input bases for which every three resolutions have two sharing a block. |
| `rank_le_three` | The [Formal Conjectures theorem](https://github.com/google-deepmind/formal-conjectures/blob/96463dae49a17c55981549f7ee072988f793956e/FormalConjectures/Wikipedia/RotaBasisConjecture.lean#L94) with the exact namespace, binders, hypotheses and conclusion. This includes the empty family at rank zero. |
| `vector_space_rank_le_three` | In dimensions at most three over a division ring, permute each independent row to make all columns independent. Different rows may repeat vectors. The zero-dimensional case only asks about the empty grid, even when Lean's finrank vanishes for an infinite-dimensional space. |

Each output family really partitions the input union. A transversal
basis already contains three distinct input points, so it has no room
for others. The rows have size three and each is hit by all three
pairwise disjoint output blocks. This also explains the intersection
formulation with `Set.ncard` in the source.

### Why two is sharp

Use the points `(x,y)` with both coordinates in `Fin 3`. A set is a
basis precisely when it contains one point of each first coordinate.
This is the pullback of the free matroid under first projection. Use
the three constant-second-coordinate sets as input bases.

Each transversal basis is the graph of a permutation. Every resolution
has one graph passing through `(0,0)`. There are only two permutations
fixing zero, so among any three resolutions two use the same graph.
The Lean proof establishes the pullback characterization and the
pigeonhole argument directly.

### Why the pair is chosen jointly

An illustrative binary example has rows `(1,2,4)`, `(2,1,5)`, and
`(5,4,2)`. Read the three-bit integers as nonzero vectors over the
two-element field, giving distinct labels to occurrences. The displayed
columns form bases. Holding the first row fixed, the feasible permutation
pairs for the other rows in zero-based one-line notation are
`(012,012)`, `(012,102)`, `(021,012)`, and `(210,210)`.
Each shares a column with the displayed arrangement, while the second
and third share none. [example.py](example.py) checks all 36 pairs
by binary linear independence. This illustration is separate from the
four compared Lean proofs.

## Proof route

1. Enumerate each finite input basis and use disjointness to give the
   entries unique labels. In rank two, exchange from each side gives a
   two-by-two matching. Ranks zero and one are immediate.
2. In rank three, record basis membership on the 84 increasing triples
   of nine labels. [RotaGrid.lean](RotaGrid.lean) derives the rules in
   [RotaRules.lean](RotaRules.lean) from Mathlib's `Matroid.IsBase.exchange`.
   Inserting a repeated label into a pair is rejected.
3. [RotaCertificate.lean](RotaCertificate.lean) first rules out the
   absence of two disjoint transversal bases. Relabel the rows so these
   two bases become columns zero and one. A second proof now forces
   a complete resolution, possibly using different columns.
4. Normalize this complete resolution. There are 36 possible resolutions
   before testing basis membership, since the first row fixes the order
   of the columns. [RotaDouble.lean](RotaDouble.lean) refutes the
   assumption that every pair of feasible resolutions shares a column.
   When a candidate already avoids all normalized columns, pairing it
   with the normalized resolution suffices. Otherwise the proof tests
   pairs of candidates with no common column. Row injectivity transports
   the resulting positional inequalities to inequalities of sets.
5. For the vector statement, put a matroid on positions, declaring an
   independent family of full dimension to be a basis. After deleting
   a label, some vector of the other basis lies outside the remaining
   span. This proves basis exchange even when two labels carry the
   same vector. Apply the grid theorem to the position matroid.

The Python generators implement a finite case split with unit propagation
and remove unused deductions. Every surviving step is a Lean proof term.
Completeness of the search, a SAT oracle and native evaluation are
unnecessary for soundness. The checked-in Lean sources build without
running the generators.

## Scope and attribution

[Wendy Chan (1995)](https://doi.org/10.1016/0012-365X(94)00071-3)
proved ordinary rank-three existence. The proof here is independent.
The [shaivsaga project](https://github.com/shaivsaga/rota-basis-rank3-lean/tree/279cd05e143da631b349cd56a5358bf4f03b54c3)
describes a separate Hall matching formalization of ordinary existence.
The [paving-matroid project](https://github.com/Svyable/500/pull/9)
uses different hypotheses and addresses other ranks as well. Neither
development is imported. The two-partition question strengthens ordinary
existence. No priority claim is made. General rank, including arbitrary
rank six, remains outside these results.

Sven Hardy Benson directed the project. OpenAI Codex developed the
strengthening, search, Lean implementation and documentation with
machine feedback. No independent human review is claimed. See
[formalization.yaml](formalization.yaml) for provenance. The project
and the adapted Formal Conjectures statements are licensed under
[Apache-2.0](../LICENSE).

## Verification and registration

Run from this directory with Elan, Python 3 and a Linux environment
supporting Bubblewrap for Comparator.

```bash
bash check.sh
bash compare.sh
```

The first command regenerates both certificates, checks the pinned
source declaration and audits the proof files with warnings as errors.
It checks the four transitive axiom reports, replays the modules, and
checks the export with Lean and Lean4Lean. The second compares the
standalone Challenge against Solution with Lean, NanoDa and con-ron.
Only Challenge contains intentional statement holes. Solution never
imports it. The allowed axioms are `propext`, `Classical.choice` and
`Quot.sound`.

For [Palomar](https://submit.palomar-registry.org/), select repository
`Svyable/formal-conjectures-proofs`, the tested full commit SHA, project
`rota-rank-three`, comparator `rota-rank-three/comparator.json` and
metadata `rota-rank-three/formalization.yaml`. The licence is at repository
root. Internal pull requests additionally call Palomar's full reusable
workflow against the head SHA with candidate maintainer settings. This
advisory run has no registry credentials. The responsible maintainer
must confirm the metadata and authorization before submission.

The comparison with Formal Conjectures concerns the source declaration,
not binary compatibility between toolchains. This project pins Lean 4.36.0.
Run `python3 preflight.py /path/to/RotaBasisConjecture.lean` to check an
upstream checkout directly. For a future
[Formal Conjectures link](https://github.com/google-deepmind/formal-conjectures/blob/96463dae49a17c55981549f7ee072988f793956e/PROOFS.md),
use the registered Palomar entry on `rank_le_three` only. The unrestricted
vector and general matroid declarations have stronger quantifiers.
