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
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Combinatorics.Matroid.IndepAxioms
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
  let := (Set.finite_of_encard_eq_coe h).fintype
  let e : s ≃ Fin n := Fintype.equivFinOfCardEq
    (ENat.natCast_inj.mp ((Set.coe_fintypeCard s).trans h))
  refine ⟨fun i => (e.symm i).val, fun _ _ he => e.symm.injective (Subtype.ext he), ?_⟩
  ext a
  constructor
  · rintro ⟨i, rfl⟩
    exact (e.symm i).property
  · intro ha
    exact ⟨e ⟨a,ha⟩, by simp⟩

private theorem enumerateRows {α : Type*} {M : Matroid α} {n : ℕ} (hr : M.eRank = n)
    {B : Fin n → Set α} (hB : ∀ i, M.IsBase (B i)) (hdisj : Pairwise (Disjoint on B)) :
    ∃ A : Fin n → Fin n → α, RotaThree.Grid M A ∧ ∀ i j, A i j ∈ B i := by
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
  exact ⟨A, grid, mem⟩

private def columns {α : Type*} {n : ℕ} (A : Fin n → Fin n → α)
    (σ : Fin n → Equiv.Perm (Fin n)) (j : Fin n) : Set α :=
  Set.range fun i => A i (σ i j)

private theorem assemble {α : Type*} {M : Matroid α} {n : ℕ}
    {A : Fin n → Fin n → α} {B : Fin n → Set α} (grid : RotaThree.Grid M A)
    (mem : ∀ i j, A i j ∈ B i) (hdisj : Pairwise (Disjoint on B))
    (σ : Fin n → Equiv.Perm (Fin n)) (hσ : ∀ j, M.IsBase (columns A σ j)) :
    (∀ j, M.IsBase (columns A σ j)) ∧ Pairwise (Disjoint on columns A σ) ∧
      ∀ j i, (columns A σ j ∩ B i).ncard = 1 := by
  unfold columns at *
  refine ⟨hσ, ?_, ?_⟩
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

/-- Rota's basis conjecture holds for arbitrary matroids of rank at most three. -/
theorem rota_basis_conjecture.variants.rank_le_three {α : Type*} (M : Matroid α) (n : ℕ)
    (hn : n ≤ 3) (hr : M.eRank = n) (B : Fin n → Set α) (hB : ∀ i, M.IsBase (B i))
    (hdisj : Pairwise (Disjoint on B)) :
    ∃ C : Fin n → Set α, (∀ i, M.IsBase (C i)) ∧ Pairwise (Disjoint on C) ∧
      ∀ i j, (C i ∩ B j).ncard = 1 := by
  obtain ⟨A, grid, mem⟩ := enumerateRows hr hB hdisj
  obtain ⟨σ, hσ⟩ := grid.layout hn
  exact ⟨columns A σ, assemble grid mem hdisj σ hσ⟩

/-- There are two partitions of the input bases into transversal bases
with no common block. A permutation of the three blocks cannot witness this. -/
theorem rota_basis_conjecture.variants.rank_three_two_partitions {α : Type*} (M : Matroid α)
    (hr : M.eRank = 3) (B : Fin 3 → Set α) (hB : ∀ i, M.IsBase (B i))
    (hdisj : Pairwise (Disjoint on B)) :
    ∃ C D : Fin 3 → Set α,
      ((∀ i, M.IsBase (C i)) ∧ Pairwise (Disjoint on C) ∧ ∀ i j, (C i ∩ B j).ncard = 1) ∧
      ((∀ i, M.IsBase (D i)) ∧ Pairwise (Disjoint on D) ∧ ∀ i j, (D i ∩ B j).ncard = 1) ∧
      ∀ i j, C i ≠ D j := by
  obtain ⟨A, grid, mem⟩ := enumerateRows (n := 3) (by simpa using hr) hB hdisj
  obtain ⟨σ, τ, hσ, hτ, sep⟩ := grid.separated
  refine ⟨columns A σ, columns A τ, assemble grid mem hdisj σ hσ, assemble grid mem hdisj τ hτ, ?_⟩
  intro j k eq
  apply sep j k
  intro i
  have hx : A i (σ i j) ∈ columns A τ k := eq ▸ (show A i (σ i j) ∈ columns A σ j from ⟨i, rfl⟩)
  obtain ⟨l, hl⟩ := hx
  have el : i = l := (grid.one hl.symm).1
  subst l
  exact (grid.one hl.symm).2

/-- Positions carry the vectors. Exchange on positions still works if two
different positions carry the same vector. -/
private theorem vectorExchange {K V ι : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] (n : ℕ) (hn : 0 < n) (hV : Module.finrank K V = n) (v : ι → V) :
    Matroid.ExchangeProperty (fun s : Set ι => LinearIndepOn K v s ∧ s.encard = n) := by
  rintro X Y ⟨hx, cx⟩ ⟨hy, cy⟩ a ⟨ha, hay⟩
  let := (Set.finite_of_encard_eq_coe cy).fintype
  have card : Fintype.card Y = n := ENat.natCast_inj.mp ((Set.coe_fintypeCard Y).trans cy)
  have : Nonempty Y := Fintype.card_pos_iff.mp (card.symm ▸ hn)
  have spans := hy.linearIndependent.span_eq_top_of_card_eq_finrank (card.trans hV.symm)
  let S := Submodule.span K (v '' (X \ {a}))
  obtain ⟨b, hb, out⟩ : ∃ b ∈ Y, v b ∉ S := by
    by_contra no
    have le : Submodule.span K (Set.range fun i : Y => v i) ≤ S := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      by_contra ho
      exact no ⟨i,i.property,ho⟩
    rw [spans] at le
    exact hx.notMem_span ha (le (Submodule.mem_top))
  have bx : b ∉ X := by
    intro h
    exact out (Submodule.subset_span ⟨b, ⟨h, fun e => hay ((Set.mem_singleton_iff.mp e) ▸ hb)⟩, rfl⟩)
  exact ⟨b, ⟨hb, bx⟩, (hx.mono Set.sdiff_subset).insert out, (Set.encard_exchange bx ha).trans cx⟩

/-- Rota's vector-space statement in dimensions at most three, over any
division ring. No distinctness assumption relates different input rows. -/
theorem rota_basis_conjecture.variants.vector_space_rank_le_three {K V : Type*}
    [DivisionRing K] [AddCommGroup V] [Module K V] (n : ℕ) (hn : n ≤ 3)
    (hV : Module.finrank K V = n) (B : Fin n → Fin n → V)
    (hB : ∀ i, LinearIndependent K (B i)) :
    ∃ σ : Fin n → Equiv.Perm (Fin n), ∀ j, LinearIndependent K fun i ↦ B i (σ i j) := by
  by_cases h : n = 0
  · obtain rfl := h
    exact ⟨fun _ => Equiv.refl _, fun j => Fin.elim0 j⟩
  have hn' : 0 < n := Nat.pos_of_ne_zero h
  let A (i j : Fin n) := (i,j)
  let v (p : Fin n × Fin n) := B p.1 p.2
  let P (s : Set (Fin n × Fin n)) := LinearIndepOn K v s ∧ s.encard = n
  have rows (i : Fin n) : P (Set.range (A i)) := by
    have inj : Injective (A i) := fun _ _ e => congrArg Prod.snd e
    refine ⟨(linearIndepOn_range_iff inj v).mpr (hB i), ?_⟩
    rw [inj.encard_range]
    simp
  let M := Matroid.ofIsBaseOfFinite (Set.finite_univ) P
    ⟨_, rows ⟨0,hn'⟩⟩ (vectorExchange n hn' hV v) (fun _ _ => Set.subset_univ _)
  have grid : RotaThree.Grid M A :=
    ⟨fun e => ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩, rows⟩
  obtain ⟨σ, bases⟩ := grid.layout hn
  refine ⟨σ, fun j => ?_⟩
  let f (i : Fin n) := A i (σ i j)
  have inj : Injective f := fun _ _ e => congrArg Prod.fst e
  have base : P (Set.range f) := bases j
  exact (linearIndepOn_range_iff inj v).mp base.1

end RotaBasisConjecture
