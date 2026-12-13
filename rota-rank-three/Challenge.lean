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

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Combinatorics.Matroid.Rank.ENat

/-!
# Rota's basis conjecture in ranks at most three

The first declaration reproduces the solved rank bound from
FormalConjectures/Wikipedia/RotaBasisConjecture.lean, including the namespace.
The matroid may have an infinite ground set. Pairwise disjointness is required
of the given bases and again of the output bases in that declaration.

The vector result permits repetitions across rows. The two remaining
theorems give a sharp multiplicity statement in rank three. Two partitions
can be chosen with no common block, and three cannot always be chosen.
-/
@[expose] public section

namespace RotaBasisConjecture

open Function

/-- The rank-three case is due to Wendy Chan (1995). -/
theorem rota_basis_conjecture.variants.rank_le_three {α : Type*} (M : Matroid α) (n : ℕ)
    (hn : n ≤ 3) (hr : M.eRank = n) (B : Fin n → Set α) (hB : ∀ i, M.IsBase (B i))
    (hdisj : Pairwise (Disjoint on B)) :
    ∃ C : Fin n → Set α, (∀ i, M.IsBase (C i)) ∧ Pairwise (Disjoint on C) ∧
      ∀ i j, (C i ∩ B j).ncard = 1 := by
  sorry

/-- Extension to bases of a vector space. Positions in different rows can
carry the same vector. The scalar division ring need not be commutative. -/
theorem rota_basis_conjecture.variants.vector_space_rank_le_three {K V : Type*}
    [DivisionRing K] [AddCommGroup V] [Module K V] (n : ℕ) (hn : n ≤ 3)
    (hV : Module.finrank K V = n) (B : Fin n → Fin n → V)
    (hB : ∀ i, LinearIndependent K (B i)) :
    ∃ σ : Fin n → Equiv.Perm (Fin n), ∀ j, LinearIndependent K fun i ↦ B i (σ i j) := by
  sorry

/-- There are two partitions of the input bases into transversal bases
with no common block. A permutation of the three blocks cannot witness this. -/
theorem rota_basis_conjecture.variants.rank_three_two_partitions {α : Type*} (M : Matroid α)
    (hr : M.eRank = 3) (B : Fin 3 → Set α) (hB : ∀ i, M.IsBase (B i))
    (hdisj : Pairwise (Disjoint on B)) :
    ∃ C D : Fin 3 → Set α,
      ((∀ i, M.IsBase (C i)) ∧ Pairwise (Disjoint on C) ∧ ∀ i j, (C i ∩ B j).ncard = 1) ∧
      ((∀ i, M.IsBase (D i)) ∧ Pairwise (Disjoint on D) ∧ ∀ i j, (D i ∩ B j).ncard = 1) ∧
      ∀ i j, C i ≠ D j := by
  sorry

/-- Sharpness on nine points. Some input admits no three resolutions
whose families of transversal bases are pairwise disjoint. -/
theorem rota_basis_conjecture.variants.rank_three_sharp :
    ∃ (M : Matroid (Fin 3 × Fin 3)) (B : Fin 3 → Set (Fin 3 × Fin 3)),
      M.eRank = 3 ∧ (∀ i, M.IsBase (B i)) ∧ Pairwise (Disjoint on B) ∧
      ∀ F : Fin 3 → Fin 3 → Set (Fin 3 × Fin 3),
        (∀ r, (∀ i, M.IsBase (F r i)) ∧ Pairwise (Disjoint on F r) ∧
          ∀ i j, (F r i ∩ B j).ncard = 1) →
        ∃ r s, r ≠ s ∧ ∃ i j, F r i = F s j := by
  sorry

end RotaBasisConjecture
