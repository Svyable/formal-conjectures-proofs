import Mathlib.Basic.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Lattice
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Tactic
set_option warningAsError true
namespace Erdos650

def Admissible3 (m r : ℕ) : Prop :=
  ∀ N : ℕ, ∀ A ⊆ Finset.Icc 1 N, A.card = m → ∀ x : ℝ, 1 ≤ x →
    ∃ a b : Fin r → ℕ, Function.Injective a ∧ Function.Injective b ∧
      (∀ i, a i ∈ A) ∧
      (∀ i, (b i : ℝ) ∈ Set.Ioo x (x + 3 * (N : ℝ))) ∧
      (∀ i, a i ∣ b i)

noncomputable def f3 (m : ℕ) : ℕ := sSup {r : ℕ | Admissible3 m r}

theorem admissible_le {m r : ℕ} (h : Admissible3 m r) : r ≤ m := by
  classical
  obtain ⟨a, b, ha, hb, hA, hB, hd⟩ :=
    h m (Finset.Icc 1 m) (by exact fun _ h => h) (by simp) 1 (by norm_num)
  have hsub : Finset.univ.image a ⊆ Finset.Icc 1 m :=
    Finset.image_subset_iff.mpr fun i _ => hA i
  simpa [Finset.card_image_of_injective _ ha] using Finset.card_le_card hsub

theorem f3_le (m : ℕ) : f3 m ≤ m := by
  apply csSup_le'
  intro r hr
  exact admissible_le hr

theorem admissible_mono {m n r : ℕ} (hmn : m ≤ n)
    (h : Admissible3 m r) : Admissible3 n r := by
  intro N A hA hc x hx
  obtain ⟨B, hBA, hB⟩ := Finset.exists_subset_card_eq (s := A) (by omega : m ≤ A.card)
  obtain ⟨a,b,ha,hb,haB,hbI,hd⟩ := h N B (hBA.trans hA) hB x hx
  exact ⟨a,b,ha,hb,fun i => hBA (haB i),hbI,hd⟩

theorem f3_nine_bounds (h : Admissible3 8 8) : 8 ≤ f3 9 ∧ f3 9 ≤ 9 := by
  refine ⟨?_,f3_le 9⟩
  exact le_csSup ⟨9, fun r hr => admissible_le hr⟩
    (admissible_mono (by decide : 8 ≤ 9) h)

theorem hall_pair_bound_nine (s g : ℕ) (hs : s ≤ 9)
    (h : 6*s ≤ g*(g-1)+4) : min s 8 ≤ g := by
  by_contra! hg
  have hsg : g < 8 := lt_of_lt_of_le hg (min_le_right _ _)
  have hgs : g < s := lt_of_lt_of_le hg (min_le_left _ _)
  interval_cases g <;> omega

theorem hall_full_of_pair_bound {ι β : Type*} [Fintype ι] [DecidableEq β]
    (hcard : Fintype.card ι ≤ 9) (t : ι → Finset β)
    (hpair : ∀ s : Finset ι, 6*s.card ≤ (s.biUnion t).card*((s.biUnion t).card-1)+4)
    (hfull : ∀ s : Finset ι, s.card = 9 → 9 ≤ (s.biUnion t).card) :
    ∃ f : ι → β, Function.Injective f ∧ ∀ i, f i ∈ t i := by
  classical
  apply (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp
  intro s
  have hs : s.card ≤ 9 := (Finset.card_le_univ s).trans hcard
  by_cases he : s.card = 9
  · rw [he]
    exact hfull s he
  · have hh := hall_pair_bound_nine s.card (s.biUnion t).card hs (hpair s)
    rwa [min_eq_left (by omega : s.card ≤ 8)] at hh

#print axioms f3_le
#print axioms f3_nine_bounds
#print axioms hall_full_of_pair_bound

-- Discharged unconditionally by Exact650.f3_nine.

end Erdos650

namespace Erdos1005
def IsFarey (n : ℕ) (q : ℚ) : Prop :=
  0 ≤ q ∧ q ≤ 1 ∧ q.den ≤ n
noncomputable def betweenCount (n : ℕ) (x y : ℚ) : ℕ :=
  {q : ℚ | IsFarey n q ∧ x < q ∧ q < y}.ncard

def BadPair (n : ℕ) (x y : ℚ) : Prop :=
  IsFarey n x ∧ IsFarey n y ∧ x < y ∧
    (x.num-y.num)*((x.den : ℤ)-y.den) < 0

noncomputable def f (n : ℕ) : ℕ :=
  sInf {k | ∃ x y : ℚ, IsFarey n x ∧ IsFarey n y ∧ x < y ∧
    (x.num-y.num)*((x.den : ℤ)-y.den) < 0 ∧ betweenCount n x y = k}

def U (n : ℕ) : ℕ :=
  n/4 + if n%4=0 then 1 else if n%4=3 then 4 else 2

def exceptions : Finset ℕ := {7,9,11,15,19,23,25,27,31,35,39,49,51,63,91}

def WXZ (n : ℕ) : ℕ :=
  U n - if n = 15 ∨ n = 27 then 2 else if n ∈ exceptions then 1 else 0

theorem exact_of_bounds (n : ℕ)
    (hlo : ∀ x y : ℚ, BadPair n x y → WXZ n ≤ betweenCount n x y)
    (hhi : ∃ x y : ℚ, BadPair n x y ∧ betweenCount n x y = WXZ n) :
    f n = WXZ n := by
  obtain ⟨x,y,⟨hx,hy,hxy,hbad⟩,hc⟩ := hhi
  have hmem : WXZ n ∈ {k | ∃ x y : ℚ, IsFarey n x ∧ IsFarey n y ∧ x < y ∧
    (x.num-y.num)*((x.den : ℤ)-y.den) < 0 ∧ betweenCount n x y = k} :=
      ⟨x,y,hx,hy,hxy,hbad,hc⟩
  apply le_antisymm
  · exact csInf_le (OrderBot.bddBelow _) hmem
  · apply le_csInf ⟨WXZ n,hmem⟩
    rintro k ⟨a,b,ha,hb,hab,hbad',rfl⟩
    exact hlo a b ⟨ha,hb,hab,hbad'⟩

#print axioms exact_of_bounds

/- BLOCKED (#1005). Exact missing lemmas for all n ≥ 4:
theorem wxz_lower (n : ℕ) (hn : 4 ≤ n) (x y : ℚ)
    (h : BadPair n x y) : WXZ n ≤ betweenCount n x y
theorem wxz_witness (n : ℕ) (hn : 4 ≤ n) :
    ∃ x y : ℚ, BadPair n x y ∧ betweenCount n x y = WXZ n
Wang–Xie–Zhao, https://arxiv.org/abs/2608.15681, Thm 1.3.
Unformalized: Thm 3.1 lower interval estimate with effective error,
Thm 4.1 central interval cases, and exact finite-range certification
through n = 5504797. exact_of_bounds is a proved reduction only.
-/

end Erdos1005
