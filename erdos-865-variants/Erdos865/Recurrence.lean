import Erdos865.Definitions
import Erdos865.CommonExtension
import Erdos865.ExtremeDegree

/-! Robust quarter recurrence for the Erdos--Sos pairwise-sums variant.
All numerical hypotheses are explicit. No asymptotic triple theorem is imported. -/

namespace Erdos865

theorem lower_core_free (A : Finset ℕ) (m q k : ℕ) (hk : 0 < k)
    (hqm : q ≤ m) (hfree : PairSumFree A k)
    (hbudget : k * (upperHoles A m).card < m - q) :
    PairSumFree (A.filter (fun a => a ≤ q)) (k - 1) := by
  intro S hSQ hSsize hSclique
  have hSA : S ⊆ A := hSQ.trans (Finset.filter_subset _ _)
  have hSq : ∀ a ∈ S, a ≤ q := by
    intro a ha
    exact (Finset.mem_filter.mp (hSQ ha)).2
  have hSk : S.card + 1 = k := by omega
  have hcost : (S.card + 1) * (upperHoles A m).card < m - q := by
    simpa only [hSk] using hbudget
  obtain ⟨c, hmc, _, hcA, hcs⟩ := exists_common_extension A S m q hqm hSq hcost
  have hcS : c ∉ S := by
    intro hc
    have := hSq c hc
    omega
  have hsize : (insert c S).card = k := by
    rw [Finset.card_insert_of_notMem hcS, hSk]
  apply hfree (insert c S) (Finset.insert_subset hcA hSA) hsize
  intro a ha b hb hab
  rcases Finset.mem_insert.mp ha with hac | haS
  · subst a
    have hbS : b ∈ S := (Finset.mem_insert.mp hb).resolve_left (Ne.symm hab)
    exact hcs b hbS
  · rcases Finset.mem_insert.mp hb with hbc | hbS
    · subst b
      simpa only [Nat.add_comm] using hcs a haS
    · exact (Finset.mem_filter.mp (hSclique a haS b hbS hab)).1

theorem middle_band_capacity (A : Finset ℕ) (m k : ℕ) (hk : 0 < k)
    (hfree : PairSumFree A k) :
    (A.filter (fun a => m / 2 < a ∧ a ≤ m)).card ≤
      (k - 1) * (((upperHoles A m).card + 3) / 2) := by
  apply sum_clique_capacity (A.filter (fun a => m / 2 < a ∧ a ≤ m))
    A (upperHoles A m) k hk
  · intro x hx y hy _
    have hxrange := (Finset.mem_filter.mp hx).2
    have hyrange := (Finset.mem_filter.mp hy).2
    by_cases hxy : x + y ∈ A
    · exact Or.inl hxy
    · right
      apply Finset.mem_sdiff.mpr
      refine ⟨?_, hxy⟩
      apply Finset.mem_Icc.mpr
      omega
  · intro S hSB hS
    exact hfree S (hSB.trans (Finset.filter_subset _ _)) hS

theorem upper_partition_card (A : Finset ℕ) (m : ℕ)
    (hA : A ⊆ Finset.Icc 1 (2 * m)) :
    (A.filter (fun a => m < a)).card + (upperHoles A m).card = m := by
  let U := A.filter (fun a => m < a)
  let H := upperHoles A m
  have hdisjoint : Disjoint U H := by
    apply Finset.disjoint_left.mpr
    intro x hxU hxH
    exact (Finset.mem_sdiff.mp hxH).2 (Finset.mem_filter.mp hxU).1
  have hunion : U ∪ H = Finset.Icc (m + 1) (2 * m) := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_union.mp hx with hxU | hxH
      · obtain ⟨hxA, hmx⟩ := Finset.mem_filter.mp hxU
        have hxrange := Finset.mem_Icc.mp (hA hxA)
        exact Finset.mem_Icc.mpr ⟨by omega, hxrange.2⟩
      · exact (Finset.mem_sdiff.mp hxH).1
    · intro hx
      by_cases hxA : x ∈ A
      · apply Finset.mem_union_left
        apply Finset.mem_filter.mpr
        exact ⟨hxA, by have := Finset.mem_Icc.mp hx; omega⟩
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hxA⟩)
  have hcount := Finset.card_union_of_disjoint hdisjoint
  rw [hunion, Nat.card_Icc] at hcount
  change U.card + H.card = m
  omega

/-- The sharper recurrence, on the explicit strict hole-budget range. -/
theorem robust_quarter_recurrence (A : Finset ℕ) (m k : ℕ) (hk : 0 < k)
    (hA : A ⊆ Finset.Icc 1 (2 * m)) (hfree : PairSumFree A k)
    (hbudget : k * (upperHoles A m).card < m - m / 2) :
    A.card + (upperHoles A m).card ≤
      m + extremal (k - 1) (m / 2) +
        (k - 1) * (((upperHoles A m).card + 3) / 2) := by
  let Q := A.filter (fun a => a ≤ m / 2)
  let B := A.filter (fun a => m / 2 < a ∧ a ≤ m)
  let U := A.filter (fun a => m < a)
  have hQfree : PairSumFree Q (k - 1) :=
    lower_core_free A m (m / 2) k hk (by omega) hfree hbudget
  have hQsub : Q ⊆ Finset.Icc 1 (m / 2) := by
    intro a ha
    obtain ⟨haA, haq⟩ := Finset.mem_filter.mp ha
    have hapos := (Finset.mem_Icc.mp (hA haA)).1
    exact Finset.mem_Icc.mpr ⟨hapos, haq⟩
  have hQcard := card_le_extremal Q (k - 1) (m / 2) hQsub hQfree
  have hBcard := middle_band_capacity A m k hk hfree
  have hUcard := upper_partition_card A m hA
  have hcover : A ⊆ Q ∪ B ∪ U := by
    intro a ha
    by_cases haq : a ≤ m / 2
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨ha, haq⟩))
    · by_cases ham : a ≤ m
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨ha, by omega, ham⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha, by omega⟩)
  have hcard := Finset.card_le_card hcover
  have hQB := Finset.card_union_le Q B
  have hQBU := Finset.card_union_le (Q ∪ B) U
  change B.card ≤ _ at hBcard
  change U.card + (upperHoles A m).card = m at hUcard
  omega

theorem quadruple_quarter_recurrence (A : Finset ℕ) (m : ℕ)
    (hA : A ⊆ Finset.Icc 1 (2 * m)) (hfree : PairSumFree A 4)
    (hbudget : 4 * (upperHoles A m).card < m - m / 2) :
    A.card + (upperHoles A m).card ≤
      m + extremal 3 (m / 2) + 3 * (((upperHoles A m).card + 3) / 2) := by
  simpa using robust_quarter_recurrence A m 4 (by omega) hA hfree hbudget

/-- A convenient affine bound, using no imported triple result. -/
theorem quadruple_half_hole_bound (A : Finset ℕ) (m : ℕ)
    (hA : A ⊆ Finset.Icc 1 (2 * m)) (hfree : PairSumFree A 4)
    (hbudget : 4 * (upperHoles A m).card < m - m / 2) :
    2 * A.card ≤ 2 * m + 2 * extremal 3 (m / 2) +
      (upperHoles A m).card + 9 := by
  have h := quadruple_quarter_recurrence A m hA hfree hbudget
  omega

end Erdos865
