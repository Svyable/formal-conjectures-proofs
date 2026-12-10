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

Direct `lean` against a built Mathlib v4.35.0-rc2 (Lean v4.35.0-rc2):

```bash
LEAN_PATH=<mathlib build paths> lean Challenge.lean   # statement surface (sorry)
LEAN_PATH=<mathlib build paths> lean Solution.lean    # sorry-free proof
```

`#print axioms Erdos150.erdos_150.variants.erdos_nesetril` reports only
`[propext, Classical.choice, Quot.sound]`. Equivalently `lake build`
inside this directory (project pins Mathlib `v4.35.0-rc2`).
