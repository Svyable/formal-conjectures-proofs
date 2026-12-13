import Erdos865.GraphCapacity
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Lean.Elab.Tactic.Omega

/-! Extreme vertices and missing sums.
Donor: John Haslegrave, Sum Index, Difference Index and Exclusive Sum Number
of Graphs, Graphs and Combinatorics 39, 32 (2023), published Theorem 4;
arXiv:2104.06959v3, Theorem 3.2, k=1. https://arxiv.org/abs/2104.06959
The two extreme stars have injective sum labels, overlapping only at the
sum of the extremes. Independently developed Lean; no copied external code
and no priority claim for the donor. -/

namespace Erdos865

def BadDegree (U H : Finset ℕ) (x : ℕ) : ℕ :=
  (U.filter fun y => y ≠ x ∧ x + y ∈ H).card

theorem extreme_badDegree_sum_le (U H : Finset ℕ) (hU : U.Nonempty) :
    BadDegree U H (U.min' hU) + BadDegree U H (U.max' hU) ≤ H.card + 1 := by
  let lo := U.min' hU
  let hi := U.max' hU
  let L := (U.filter fun y => y ≠ lo ∧ lo + y ∈ H).image (fun y => lo + y)
  let R := (U.filter fun y => y ≠ hi ∧ hi + y ∈ H).image (fun y => hi + y)
  have hLcard : L.card = BadDegree U H lo := by
    dsimp [L, BadDegree]
    exact Finset.card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)
  have hRcard : R.card = BadDegree U H hi := by
    dsimp [R, BadDegree]
    exact Finset.card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)
  have hL : L ⊆ H := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    exact (Finset.mem_filter.mp hy).2.2
  have hR : R ⊆ H := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    exact (Finset.mem_filter.mp hy).2.2
  have hinter : L ∩ R ⊆ {lo + hi} := by
    intro z hz
    obtain ⟨hleft, hright⟩ := Finset.mem_inter.mp hz
    obtain ⟨y, hy, hzy⟩ := Finset.mem_image.mp hleft
    obtain ⟨w, hw, hzw⟩ := Finset.mem_image.mp hright
    have hyhi : y ≤ hi := U.le_max' y (Finset.mem_filter.mp hy).1
    have hlow : lo ≤ w := U.min'_le w (Finset.mem_filter.mp hw).1
    apply Finset.mem_singleton.mpr
    omega
  have h_union : (L ∪ R).card ≤ H.card :=
    Finset.card_le_card (Finset.union_subset hL hR)
  have h_inter : (L ∩ R).card ≤ 1 := by
    simpa using Finset.card_le_card hinter
  have hcount := Finset.card_union_add_card_inter L R
  change BadDegree U H lo + BadDegree U H hi ≤ H.card + 1
  omega

theorem exists_low_badDegree (U H : Finset ℕ) (hU : U.Nonempty) :
    ∃ x ∈ U, 2 * BadDegree U H x ≤ H.card + 1 := by
  have hsum := extreme_badDegree_sum_le U H hU
  by_cases hlo : 2 * BadDegree U H (U.min' hU) ≤ H.card + 1
  · exact ⟨U.min' hU, U.min'_mem hU, hlo⟩
  · refine ⟨U.max' hU, U.max'_mem hU, ?_⟩
    omega

theorem exists_badDegree_le_half (U H : Finset ℕ) (hU : U.Nonempty) :
    ∃ x ∈ U, BadDegree U H x ≤ (H.card + 1) / 2 := by
  obtain ⟨x, hx, hdegree⟩ := exists_low_badDegree U H hU
  refine ⟨x, hx, ?_⟩
  omega

theorem hereditary_badDegree_of_sum_cover (V A H : Finset ℕ)
    (hcover : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → x + y ∈ A ∨ x + y ∈ H) :
    HereditaryBadDegree (fun x y : ℕ => x + y ∈ A) V ((H.card + 1) / 2) := by
  intro U hUV hU
  obtain ⟨x, hx, hdegree⟩ := exists_badDegree_le_half U H hU
  refine ⟨x, hx, ?_⟩
  calc
    (U.filter fun y => y ≠ x ∧ ¬ x + y ∈ A).card ≤ BadDegree U H x := by
      apply Finset.card_le_card
      intro y hy
      obtain ⟨hyU, hyx, hyA⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr
        ⟨hyU, hyx, (hcover x (hUV hx) y (hUV hyU) (Ne.symm hyx)).resolve_left hyA⟩
    _ ≤ (H.card + 1) / 2 := hdegree

theorem sum_clique_capacity (V A H : Finset ℕ) (k : ℕ) (hk : 0 < k)
    (hcover : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → x + y ∈ A ∨ x + y ∈ H)
    (hfree : ∀ S : Finset ℕ, S ⊆ V → S.card = k →
      ¬ RelationClique (fun x y : ℕ => x + y ∈ A) S) :
    V.card ≤ (k - 1) * ((H.card + 3) / 2) := by
  have hcapacity := card_le_of_no_clique_size
    (fun x y : ℕ => x + y ∈ A)
    (fun x y h => by simpa [Nat.add_comm] using h)
    ((H.card + 1) / 2) k hk V (hereditary_badDegree_of_sum_cover V A H hcover) hfree
  have hround : (H.card + 1) / 2 + 1 = (H.card + 3) / 2 := by omega
  simpa only [hround] using hcapacity

end Erdos865
