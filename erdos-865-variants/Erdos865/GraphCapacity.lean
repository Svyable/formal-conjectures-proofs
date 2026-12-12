import Mathlib.Data.Finset.Card

/-! Clique capacity from hereditary missing-edge bounds.
A greedy finite graph bridge. This is a donor mechanism, with no priority claim. -/

namespace Erdos865
variable {α : Type*} [DecidableEq α]

def RelationClique (R : α → α → Prop) (S : Finset α) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → R a b

def HereditaryBadDegree (R : α → α → Prop) [DecidableRel R]
    (V : Finset α) (d : ℕ) : Prop :=
  ∀ U : Finset α, U ⊆ V → U.Nonempty →
    ∃ v ∈ U, (U.filter (fun w => w ≠ v ∧ ¬ R v w)).card ≤ d

theorem clique_of_hereditary_bad_degree (R : α → α → Prop) [DecidableRel R]
    (hSymm : ∀ a b, R a b → R b a) (d r : ℕ) (V : Finset α)
    (hdeg : HereditaryBadDegree R V d) (hcard : r * (d + 1) < V.card) :
    ∃ S : Finset α, S ⊆ V ∧ S.card = r + 1 ∧ RelationClique R S := by
  induction r generalizing V with
  | zero =>
      have hV : V.Nonempty := Finset.card_pos.mp (by simpa using hcard)
      obtain ⟨v, hv⟩ := hV
      refine ⟨{v}, ?_, by simp, ?_⟩
      · simpa using hv
      · intro a ha b hb hab
        simp only [Finset.mem_singleton] at ha hb
        exact (hab (ha.trans hb.symm)).elim
  | succ r ih =>
      have hV : V.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v, hv, hvdeg⟩ := hdeg V (Finset.Subset.refl _) hV
      let W := V.filter (fun w => w ≠ v ∧ R v w)
      let B := V.filter (fun w => w ≠ v ∧ ¬ R v w)
      have hWV : W ⊆ V := Finset.filter_subset _ _
      have hcover : V ⊆ insert v B ∪ W := by
        intro w hw
        by_cases hwv : w = v
        · subst w
          simp
        · by_cases hvw : R v w
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, hwv, hvw⟩)
          · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem
              (Finset.mem_filter.mpr ⟨hw, hwv, hvw⟩))
      have hBcard : B.card ≤ d := hvdeg
      have hcardVW : V.card ≤ W.card + (d + 1) := by
        calc
          V.card ≤ (insert v B ∪ W).card := Finset.card_le_card hcover
          _ ≤ (insert v B).card + W.card := Finset.card_union_le _ _
          _ ≤ B.card + 1 + W.card := Nat.add_le_add_right (Finset.card_insert_le _ _) _
          _ ≤ W.card + (d + 1) := by omega
      have hWcard : r * (d + 1) < W.card := by
        rw [Nat.succ_mul] at hcard
        omega
      have hWdeg : HereditaryBadDegree R W d := by
        intro U hUW hU
        exact hdeg U (hUW.trans hWV) hU
      obtain ⟨S, hSW, hScard, hSclique⟩ := ih W hWdeg hWcard
      have hvS : v ∉ S := by
        intro hvS
        exact (Finset.mem_filter.mp (hSW hvS)).2.1 rfl
      refine ⟨insert v S, ?_, ?_, ?_⟩
      · exact Finset.insert_subset hv (hSW.trans hWV)
      · rw [Finset.card_insert_of_notMem hvS, hScard]
      · intro a ha b hb hab
        by_cases hav : a = v
        · subst a
          have hbS : b ∈ S := (Finset.mem_insert.mp hb).resolve_left (Ne.symm hab)
          exact (Finset.mem_filter.mp (hSW hbS)).2.2
        · have haS : a ∈ S := (Finset.mem_insert.mp ha).resolve_left hav
          by_cases hbv : b = v
          · subst b
            exact hSymm _ _ (Finset.mem_filter.mp (hSW haS)).2.2
          · have hbS : b ∈ S := (Finset.mem_insert.mp hb).resolve_left hbv
            exact hSclique a haS b hbS hab

theorem card_le_of_no_clique (R : α → α → Prop) [DecidableRel R]
    (hSymm : ∀ a b, R a b → R b a) (d r : ℕ) (V : Finset α)
    (hdeg : HereditaryBadDegree R V d)
    (hfree : ∀ S : Finset α, S ⊆ V → S.card = r + 1 → ¬ RelationClique R S) :
    V.card ≤ r * (d + 1) := by
  by_contra h
  have hlt : r * (d + 1) < V.card := Nat.lt_of_not_ge h
  obtain ⟨S, hSV, hSsize, hS⟩ := clique_of_hereditary_bad_degree R hSymm d r V hdeg hlt
  exact hfree S hSV hSsize hS

theorem card_le_of_no_clique_size (R : α → α → Prop) [DecidableRel R]
    (hSymm : ∀ a b, R a b → R b a) (d r : ℕ) (hr : 0 < r) (V : Finset α)
    (hdeg : HereditaryBadDegree R V d)
    (hfree : ∀ S : Finset α, S ⊆ V → S.card = r → ¬ RelationClique R S) :
    V.card ≤ (r - 1) * (d + 1) := by
  apply card_le_of_no_clique R hSymm d (r - 1) V hdeg
  intro S hSV hSsize
  apply hfree S hSV
  omega

end Erdos865
