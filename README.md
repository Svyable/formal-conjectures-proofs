# Formal Conjectures Proofs

Lean 4 proofs of statements from
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures),
packaged for [Palomar](https://palomar-registry.org/) registration: one
self-contained Lake project per problem subdirectory (`Challenge.lean`,
`Solution.lean`, `comparator.json`, `formalization.yaml`, `lakefile.toml`,
`lean-toolchain` pinned to Lean v4.35.0-rc2 / Mathlib v4.35.0-rc2).

Each `Solution.lean` is sorry-free and uses only the standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). These are classical
formalizations of known results; no new mathematics or priority is claimed.

| Directory | Theorem | Source |
| --- | --- | --- |
| [`erdos-150/`](erdos-150/README.md) | `Erdos150.erdos_150.variants.erdos_nesetril` | Erdős Problem 150 (Erdős–Nešetřil minimal-cut question, Erdős 1988) |

Licensed under the Apache License 2.0.
