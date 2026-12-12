# Erdős 963: affine collision wall (free finite variant)

This packet isolates an unconditional finite affine-dissociation statement. It makes no claim to historical novelty or to a resolution of Erdős #963. Certification is revision-specific: a commit is accepted only when its dedicated CI workflow compiles the complete file with warnings as errors, checks all eleven named axiom reports, rejects proof placeholders and native evaluation, and passes the independent finite replay.

## Exact specification

Let a finite indexed family be `a_i + t * b_i`, with natural coefficients. Indexed dissociation means that its subset-sum map is injective: repeated values retain their distinct indices.

Pair dissociation means injectivity of the pair of subset sums `(sum a_i, sum b_i)`. The main equivalence is:

> If `sum_i a_i < t`, indexed dissociation at `t` is equivalent to pair dissociation.

For each fixed pair of subsets, a collision at two distinct parameters forces both coefficient sums to agree. Those equalities then force a collision at every parameter. Otherwise that pair collides at at most one parameter.

The proof first recovers the low coordinate modulo `t`, then cancels multiplication to recover the high coordinate. Every subset satisfies the low-coordinate bound. Two evaluations determine the coefficients by subtraction over the integers.

## Scope and bridge ledger

The model is finite and indexed, with natural coefficients and a strict parameter bound. Each hypothesis is explicit in `Solution.lean`. No density statement is used.

The source target is [FC #963 at cf60de791cff8b8c2fb55d4d0c1f30359bb52047](https://github.com/Svyable/formal-conjectures/blob/cf60de791cff8b8c2fb55d4d0c1f30359bb52047/FormalConjectures/ErdosProblems/963.lean), whose arbitrary-real and positive-real extraction statements are not proved here. The relabeling from indexed dissociation to Mathlib's set-valued `AddDissociated` is also not formalized here.

Pyramid: affine coefficient arithmetic suggests the model. Bridge: summation preserves the two affine coefficients. Clone: this packet proves that bridge independently; no proof status is inherited from another repository. Reflect: finite carry and permanent balanced relations are distinct obstructions. Setting every `b_i = 1` gives the equal-cardinality translation variant.

The mechanism is elementary finite radix modeling. An earlier Palomar recent-snapshot scan was incomplete and does not establish uniqueness. No Palomar submission has been made, and no original-problem or novelty status is requested.

## Positive example and falsifiers

- Positive perturbation: `[0, 1, 2, 4]` shifted by any `t > 7` is indexed dissociated.
- Permanent obstruction: `[0, 1, 2, 3]` shifted by any `t` retains `0 + 3 = 1 + 2`.
- Strict boundary: coefficient pairs `(1, 0)` and `(0, 1)` collide at `t = sum a_i = 1`.
- Heuristic null: choosing `t = 1` can fail even when the coefficient pairs are dissociated.

The Python replay enumerates all families of length zero through four with both coefficients in `{0, 1, 2}`: 7,381 families and 1,727,605 ordered subset pairs, each checked at two safe parameters. The pinned expected counts are 946 heuristic-null failures, 270 boundary failures, 6,308 permanent-collision families, and 1,073 pair-dissociated families. This replay has independently completed with exit code zero. It is a finite cross-check, not the universal proof.

## Reproduction and acceptance gate

Run from this directory:

```sh
python3 replay.py
lake exe cache get
lake env lean -DwarningAsError=true Solution.lean
```

Lean is pinned to `v4.35.0-rc2`, Mathlib to `065356127b1dc0016f66b7283ce0ce2c4055aa55`, and all transitive dependencies are locked in `lake-manifest.json`.

The workflow checks out and records the exact submitted commit. It audits these declarations: `encode_eq`, `radix_eq_iff`, `two_points`, `sum_le_total`, `safe_iff`, `collision_two_points`, `permanent_collision`, `boundary_falsifier`, `balanced_falsifier`, `perturbation_pair`, and `positive_perturbation`. The only permitted axioms are `propext`, `Classical.choice`, and `Quot.sound`.

## Exact wall and next flip

A quantitative extraction theorem for pair-dissociated subsets remains absent. Encoding an already dissociated family supplies no lower bound on the size of such a family. The next useful step is an extraction bound with hypotheses that can actually be discharged for the original real-set problem; this packet establishes neither that reduction nor the original resolution.
