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

public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Tactic.Choose
public import RotaGrid

/-!
# Rota's basis conjecture in ranks at most three

The theorem statement is from Formal Conjectures. The proof enumerates each
input basis and uses the row permutations supplied by `RotaThree.Grid.layout`.
-/
@[expose] public section

open Function

namespace RotaBasisConjecture

/-- Enumerate each finite basis without requiring the ground set to be finite. -/
private theorem enumerateBase {α : Type*} {n : ℕ} {s : Set α} (h : s.encard = n) :
    ∃ f : Fin n → α, Injective f ∧ Set.range f = s := by
  letI := (Set.finite_of_encard_eq_coe h).fintype
  let e : s ≃ Fin n := Fintype.equivFinOfCardEq
    (ENat.natCast_inj.mp ((Set.coe_fintypeCard s).trans h))
  refine ⟨fun i => (e.symm i).val, fun _ _ he => e.symm.injective (Subtype.ext he), ?_⟩
  ext a
  constructor
  · rintro ⟨i, rfl⟩
    exact (e.symm i).property
  · intro ha
    exact ⟨e ⟨a,ha⟩, by simp⟩

/-- Rota's basis conjecture holds for arbitrary matroids of rank at most three. -/
theorem rota_basis_conjecture.variants.rank_le_three {α : Type*} (M : Matroid α) (n : ℕ)
    (hn : n ≤ 3) (hr : M.eRank = n) (B : Fin n → Set α) (hB : ∀ i, M.IsBase (B i))
    (hdisj : Pairwise (Disjoint on B)) :
    ∃ C : Fin n → Set α, (∀ i, M.IsBase (C i)) ∧ Pairwise (Disjoint on C) ∧
      ∀ i j, (C i ∩ B j).ncard = 1 := by
  choose A inj rows using fun i => enumerateBase ((hB i).encard_eq_eRank.trans hr)
  have mem (i j : Fin n) : A i j ∈ B i := by
    rw [← rows i]
    exact Set.mem_range_self j
  have grid : RotaThree.Grid M A := by
    constructor
    · intro i j k l eq
      have hik : i = k := by
        by_contra ne
        exact Set.disjoint_left.mp (hdisj ne) (mem i j) (eq.symm ▸ mem k l)
      subst k
      exact ⟨rfl, inj i eq⟩
    · intro i
      rw [rows i]
      exact hB i
  obtain ⟨σ, hσ⟩ := grid.layout hn
  refine ⟨fun j => Set.range (fun i => A i (σ i j)), hσ, ?_, ?_⟩
  · intro j k ne
    apply Set.disjoint_left.mpr
    rintro x ⟨i,rfl⟩ ⟨l,eq⟩
    obtain ⟨rfl, e⟩ := grid.one eq
    exact ne ((σ l).injective e.symm)
  · intro j i
    have hit : (Set.range (fun k => A k (σ k j)) ∩ B i) = {A i (σ i j)} := by
      ext x
      rw [Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨k,rfl⟩, hx⟩
        have ki : k = i := by
          by_contra ne
          exact Set.disjoint_left.mp (hdisj ne) (mem k _) hx
        subst k
        rfl
      · rintro rfl
        exact ⟨⟨i,rfl⟩, mem i _⟩
    rw [hit, Set.ncard_singleton]

end RotaBasisConjecture
