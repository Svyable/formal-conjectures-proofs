/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# Erdős Problem 150

Proved Solution for `Erdos150.erdos_150.variants.erdos_nesetril` in
`google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/150.lean`),
matching `Challenge.lean` in this directory.

The negation already fails at `m = 1`: the cycle graph `C₅` on five vertices has at
least five minimal cuts (the five non-adjacent pairs), each certified by kernel
`decide` on the decidable `Preconnected` instances for induced subgraphs of `C₅`.
Hence `maxMinimalCuts 5 ≥ 5 ≠ 3¹`, refuting `∀ m, maxMinimalCuts (3m + 2) = 3^m`
without invoking the asymptotic lower bound of Gaspers–Mackenzie [GaMa18].
-/

@[expose] public section

namespace Erdos150

/-- A *minimal cut* of a graph `G` is a minimal set `T` of vertices whose removal disconnects
`G`, that is, `G - T` fails to be preconnected while `G - S` is preconnected for every `S ⊂ T`. -/
def IsMinimalCut {V : Type*} (G : SimpleGraph V) (T : Set V) : Prop :=
  ¬ (G.induce Tᶜ).Preconnected ∧ ∀ S ⊂ T, (G.induce Sᶜ).Preconnected

/-- The maximum number $c(n)$ of minimal cuts a graph on $n$ vertices can have. -/
noncomputable def maxMinimalCuts (n : ℕ) : ℕ :=
  sSup {k | ∃ G : SimpleGraph (Fin n), {T : Set (Fin n) | IsMinimalCut G T}.ncard = k}

/-- If `T = {a, b}` in `C₅` is not preconnected after removal, then `T` is a minimal cut:
the only proper subsets of `T` are `∅`, `{a}`, `{b}`, and removing at most one vertex
from `C₅` leaves a preconnected graph (checked by `decide`). -/
theorem isMinimalCut_pair {a b : Fin 5}
    (h : ¬ ((SimpleGraph.cycleGraph 5).induce ({a, b} : Set (Fin 5))ᶜ).Preconnected) :
    IsMinimalCut (SimpleGraph.cycleGraph 5) ({a, b} : Set (Fin 5)) := by
  refine ⟨h, fun S hS => ?_⟩
  have hsub : S ⊆ ({a, b} : Set (Fin 5)) := hS.1
  have hne : S ≠ ({a, b} : Set (Fin 5)) := ne_of_ssubset hS
  have hall1 : ∀ x : Fin 5,
      ((SimpleGraph.cycleGraph 5).induce ({x} : Set (Fin 5))ᶜ).Preconnected := by
    decide +kernel
  have hall0 : ((SimpleGraph.cycleGraph 5).induce (∅ : Set (Fin 5))ᶜ).Preconnected := by
    decide +kernel
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
  · exfalso; apply hne
    ext x
    constructor
    · intro hx; exact hsub hx
    · intro hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact ha
      · exact hb
  · have hSeq : S = {a} := by
      ext x
      constructor
      · intro hx
        have hx' := hsub hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx'
        rcases hx' with rfl | rfl
        · simp
        · exact absurd hx hb
      · intro hx
        simp only [Set.mem_singleton_iff] at hx
        rwa [hx]
    rw [hSeq]; exact hall1 a
  · have hSeq : S = {b} := by
      ext x
      constructor
      · intro hx
        have hx' := hsub hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx'
        rcases hx' with rfl | rfl
        · exact absurd hx ha
        · simp
      · intro hx
        simp only [Set.mem_singleton_iff] at hx
        rwa [hx]
    rw [hSeq]; exact hall1 b
  · have hSeq : S = ∅ := by
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hx
      have hx' := hsub hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx'
      rcases hx' with rfl | rfl
      · exact ha hx
      · exact hb hx
    rw [hSeq]; exact hall0

/-- The five non-adjacent pairs in `C₅` are minimal cuts, so `C₅` has at least five
minimal cuts. -/
theorem five_le_ncard_minimalCuts_cycleGraph :
    5 ≤ {T : Set (Fin 5) | IsMinimalCut (SimpleGraph.cycleGraph 5) T}.ncard := by
  have hmem : ∀ T ∈ ({({0, 2} : Set (Fin 5)), {0, 3}, {1, 3}, {1, 4}, {2, 4}} :
      Finset (Set (Fin 5))), IsMinimalCut (SimpleGraph.cycleGraph 5) T := by
    intro T hT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl | rfl | rfl | rfl
    · exact isMinimalCut_pair (by decide +kernel)
    · exact isMinimalCut_pair (by decide +kernel)
    · exact isMinimalCut_pair (by decide +kernel)
    · exact isMinimalCut_pair (by decide +kernel)
    · exact isMinimalCut_pair (by decide +kernel)
  have hcard : (({({0, 2} : Set (Fin 5)), {0, 3}, {1, 3}, {1, 4}, {2, 4}} :
      Finset (Set (Fin 5)))).card = 5 := by
    rw [Finset.card_insert_of_notMem (by simp [Set.ext_iff]; decide +kernel),
      Finset.card_insert_of_notMem (by simp [Set.ext_iff]; decide +kernel),
      Finset.card_insert_of_notMem (by simp [Set.ext_iff]; decide +kernel),
      Finset.card_insert_of_notMem (by simp [Set.ext_iff]; decide +kernel),
      Finset.card_singleton]
  have hle := Set.ncard_le_ncard (s := ↑({({0, 2} : Set (Fin 5)), {0, 3}, {1, 3}, {1, 4}, {2, 4}} :
      Finset (Set (Fin 5))))
    (t := {T : Set (Fin 5) | IsMinimalCut (SimpleGraph.cycleGraph 5) T})
    (by intro T hT; exact hmem T (Finset.mem_coe.mp hT))
    (Set.finite_univ.subset (Set.subset_univ _))
  rwa [Set.ncard_coe_finset, hcard] at hle

/-- `C₅` shows `maxMinimalCuts 5 ≥ 5`. -/
theorem five_le_maxMinimalCuts_five : 5 ≤ maxMinimalCuts 5 := by
  refine five_le_ncard_minimalCuts_cycleGraph.trans ?_
  unfold maxMinimalCuts
  refine le_csSup ⟨32, ?_⟩ ⟨SimpleGraph.cycleGraph 5, rfl⟩
  rintro k ⟨G, rfl⟩
  refine (Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ).trans_eq ?_
  simp [Set.ncard_univ]

/--
Asked by Erdős and Nešetřil, who also ask whether $c(3m+2)=3^m$.

Note that the lower bound $1.4457\leq \alpha$ of Gaspers and Mackenzie [GaMa18] provides a
negative answer to the above question of Erdős and Nešetřil.
-/
theorem erdos_150.variants.erdos_nesetril :
    ¬ ∀ m : ℕ, maxMinimalCuts (3 * m + 2) = 3 ^ m := by
  intro h
  have h1 := h 1
  norm_num at h1
  have h5 := five_le_maxMinimalCuts_five
  omega

end Erdos150
