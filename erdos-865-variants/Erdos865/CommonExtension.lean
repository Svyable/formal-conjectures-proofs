import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Order.Interval.Finset.Nat

namespace Erdos865

private theorem card_biUnion_le_mul_bound
    {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (I : Finset ι) (B : ι → Finset α) (h : ℕ)
    (hB : ∀ i ∈ I, (B i).card ≤ h) :
    (I.biUnion B).card ≤ I.card * h := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
      have hiB : (B i).card ≤ h := hB i (Finset.mem_insert_self _ _)
      have hIB : (I.biUnion B).card ≤ I.card * h :=
        ih (fun j hj => hB j (Finset.mem_insert_of_mem hj))
      rw [Finset.biUnion_insert, Finset.card_insert_of_notMem hi, Nat.add_mul]
      have hUnion := Finset.card_union_le (B i) (I.biUnion B)
      omega

theorem exists_avoiding_finite_images
    {ι α β : Type*} [DecidableEq ι] [DecidableEq α] [DecidableEq β]
    (I : Finset ι) (C : Finset α) (H : Finset β) (f : ι → α → β)
    (hinj : ∀ i ∈ I, Function.Injective (f i))
    (hcard : I.card * H.card < C.card) :
    ∃ c ∈ C, ∀ i ∈ I, f i c ∉ H := by
  classical
  let B : ι → Finset α := fun i => C.filter (fun c => f i c ∈ H)
  have hB : ∀ i ∈ I, (B i).card ≤ H.card := by
    intro i hi
    apply Finset.card_le_card_of_injOn (f i)
    · intro c hc
      exact (Finset.mem_filter.mp hc).2
    · intro x _ y _ hxy
      exact hinj i hi hxy
  have hUnion : (I.biUnion B).card ≤ I.card * H.card :=
    card_biUnion_le_mul_bound I B H.card hB
  obtain ⟨c, hc, hcnot⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt hUnion hcard)
  refine ⟨c, hc, ?_⟩
  intro i hi hci
  exact hcnot (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨hc, hci⟩⟩)

def upperHoles (A : Finset ℕ) (m : ℕ) : Finset ℕ :=
  Finset.Icc (m + 1) (2 * m) \ A

theorem exists_common_extension
    (A S : Finset ℕ) (m q : ℕ)
    (hqm : q ≤ m)
    (hSq : ∀ a ∈ S, a ≤ q)
    (hbudget : (S.card + 1) * (upperHoles A m).card < m - q) :
    ∃ c : ℕ, m < c ∧ c ≤ 2 * m ∧ c ∈ A ∧ ∀ a ∈ S, c + a ∈ A := by
  let C := Finset.Icc (m + 1) (2 * m - q)
  let I := insert 0 S
  have hCcard : C.card = m - q := by
    dsimp [C]
    rw [Nat.card_Icc]
    omega
  have hIcard : I.card ≤ S.card + 1 := Finset.card_insert_le _ _
  have hcost : I.card * (upperHoles A m).card < C.card := by
    rw [hCcard]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hIcard) hbudget
  have hinj : ∀ a ∈ I, Function.Injective (fun c : ℕ => c + a) := by
    intro a _ x y hxy
    exact Nat.add_right_cancel hxy
  obtain ⟨c, hc, havoid⟩ :=
    exists_avoiding_finite_images I C (upperHoles A m) (fun a c => c + a) hinj hcost
  have hc_bounds : m + 1 ≤ c ∧ c ≤ 2 * m - q := Finset.mem_Icc.mp hc
  have htranslate : ∀ a ∈ I, c + a ∈ A := by
    intro a ha
    have haq : a ≤ q := by
      rcases Finset.mem_insert.mp ha with rfl | haS
      · omega
      · exact hSq a haS
    have hRange : c + a ∈ Finset.Icc (m + 1) (2 * m) := by
      apply Finset.mem_Icc.mpr
      omega
    by_contra hnot
    exact havoid a ha (Finset.mem_sdiff.mpr ⟨hRange, hnot⟩)
  refine ⟨c, by omega, by omega, ?_, ?_⟩
  · simpa using htranslate 0 (Finset.mem_insert_self _ _)
  · intro a ha
    exact htranslate a (Finset.mem_insert_of_mem ha)

end Erdos865
