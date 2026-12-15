# Erdős Problem 150 — Erdős–Nešetřil variant

Proves `Erdos150.erdos_150.variants.erdos_nesetril` from
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures)
(`FormalConjectures/ErdosProblems/150.lean`):

> ¬ ∀ m : ℕ, maxMinimalCuts (3 * m + 2) = 3 ^ m

where `maxMinimalCuts n` is the maximum number of minimal cuts of an
`n`-vertex graph.

## Proof idea

The universal claim already fails at `m = 1`. The cycle graph `C₅` has at
least five minimal cuts — its five non-adjacent vertex pairs — so
`maxMinimalCuts 5 ≥ 5 ≠ 3¹`. Each pair is certified a minimal cut by kernel
`decide` (Mathlib's decidable `Preconnected` instance for induced subgraphs
of `C₅`), with the proper-subset condition discharged by casing on
`S ∈ {∅, {a}, {b}}`. This is a classical formalization of a known answer;
no new mathematics is claimed.

## Verification

Lean v4.35.0-rc2 and Mathlib commit `065356127b1dc0016f66b7283ce0ce2c4055aa55` (the v4.35.0-rc2 tag):

```bash
lake update
lake exe cache get
lake build
python3 verify.py
```

`#print axioms Erdos150.erdos_150.variants.erdos_nesetril` reports only
`[propext, Classical.choice, Quot.sound]`. Equivalently `lake build`
inside this directory. `Challenge` imports the proved `Solution`, so both
module surfaces are proof-backed. The verification script byte-matches the
theorem and its definitions against immutable upstream commit
`e45e0484418a66ec3bf9a9abcf36a5aa40fd7268` and checks both exports' axiom inventories.
The GitHub workflow records the exact head and reproduces these checks.
