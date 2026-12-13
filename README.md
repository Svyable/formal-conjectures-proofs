# Formal Conjectures Proofs

Lean 4 proofs of statements from
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures),
packaged for [Palomar](https://palomar-registry.org/) registration: one
self-contained Lake project per problem subdirectory (`Challenge.lean`,
`Solution.lean`, `comparator.json`, `formalization.yaml`, `lakefile.toml`,
a project-specific `lean-toolchain` and pinned Mathlib).

Each `Solution.lean` is sorry-free and uses only the standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). The projects distinguish known statements from extensions.
No priority is claimed.

| Directory | Theorem | Source |
| --- | --- | --- |
| [`rota-rank-three/`](rota-rank-three/README.md) | Rota in ranks ≤ 3, a sharp two-partition bound and the division-ring variant | [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/96463dae49a17c55981549f7ee072988f793956e/FormalConjectures/Wikipedia/RotaBasisConjecture.lean), Chan (1995) and extensions |
| [`erdos-150/`](erdos-150/README.md) | `Erdos150.erdos_150.variants.erdos_nesetril` | Erdős Problem 150 (Erdős–Nešetřil minimal-cut question, Erdős 1988) |

Licensed under the Apache License 2.0.
