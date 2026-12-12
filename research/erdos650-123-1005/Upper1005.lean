import Base
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Int.Interval
import Mathlib.Tactic

set_option warningAsError true
namespace Erdos1005

def frac (a b : ℤ) : ℚ := (a : ℚ) / (b : ℚ)

theorem reduced_numden (a b : ℤ) (hb : 0 < b)
    (hc : Nat.Coprime a.natAbs b.natAbs) :
    (frac a b).num = a ∧ ((frac a b).den : ℤ) = b := by
  exact ⟨Rat.num_div_eq_of_coprime hb hc, Rat.den_div_eq_of_coprime hb hc⟩

theorem coprime_of_int_unit {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∃ u v : ℤ, u*a+v*b=1) : Nat.Coprime a.natAbs b.natAbs := by
  obtain ⟨u,v,huv⟩ := h
  apply Nat.coprime_of_dvd'
  intro k hk hka hkb
  have hka' : (k : ℤ) ∣ a := by
    have hh : (k : ℤ) ∣ (a.natAbs : ℤ) := by exact_mod_cast hka
    rwa [Int.natAbs_of_nonneg ha] at hh
  have hkb' : (k : ℤ) ∣ b := by
    have hh : (k : ℤ) ∣ (b.natAbs : ℤ) := by exact_mod_cast hkb
    rwa [Int.natAbs_of_nonneg hb] at hh
  have hh := dvd_add (dvd_mul_of_dvd_right hka' u) (dvd_mul_of_dvd_right hkb' v)
  rw [huv] at hh
  have h1 : k ∣ 1 := by exact_mod_cast hh
  omega

theorem frac_farey {n : ℕ} {a b : ℤ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b) (hn : b ≤ n)
    (hc : Nat.Coprime a.natAbs b.natAbs) : IsFarey n (frac a b) := by
  have h := reduced_numden a b hb hc
  refine ⟨div_nonneg (by exact_mod_cast ha) (by exact_mod_cast hb.le),?_,?_⟩
  · exact (div_le_one₀ (by exact_mod_cast hb)).mpr (by exact_mod_cast hab)
  · exact_mod_cast h.2 ▸ hn

theorem bad_frac {n : ℕ} {a b c d : ℤ}
    (ha : 0 ≤ a) (hac : a < c) (hab : a ≤ b) (hcd : c ≤ d)
    (hd : 0 < d) (hdb : d < b) (hbn : b ≤ n)
    (hc1 : Nat.Coprime a.natAbs b.natAbs)
    (hc2 : Nat.Coprime c.natAbs d.natAbs) :
    BadPair n (frac a b) (frac c d) := by
  have hb : 0 < b := by omega
  have hc : 0 ≤ c := by omega
  have h1 := reduced_numden a b hb hc1
  have h2 := reduced_numden c d hd hc2
  refine ⟨frac_farey ha hab hb hbn hc1,frac_farey hc hcd hd (by omega) hc2,?_,?_⟩
  · unfold frac
    apply (div_lt_div_iff₀ (by exact_mod_cast hb) (by exact_mod_cast hd)).mpr
    have ht : a*d < c*b := by
      nlinarith [mul_nonneg ha (show 0 ≤ b-d by omega),
        mul_pos (show 0 < c-a by omega) hb]
    exact_mod_cast ht
  · rw [h1.1,h1.2,h2.1,h2.2]
    exact mul_neg_of_neg_of_pos (by omega) (by omega)

theorem rat_half_of_defect_zero (q : ℚ)
    (h : (q.den : ℤ)=2*q.num) : q = 1/2 := by
  have hd : (0 : ℚ) < q.den := by exact_mod_cast q.pos
  have he : (q.den : ℚ) = 2*(q.num : ℚ) := by exact_mod_cast h
  rw [← Rat.num_div_den q]
  apply (div_eq_iff (ne_of_gt hd)).2
  linarith

theorem not_even_reduced (q : ℚ) (ha : 2 ∣ q.num) (hb : 2 ∣ (q.den : ℤ)) : False := by
  have ha' : 2 ∣ q.num.natAbs := by
    obtain ⟨k,hk⟩ := ha
    rw [hk, Int.natAbs_mul]
    exact dvd_mul_right _ _
  have hb' : 2 ∣ q.den := by exact_mod_cast hb
  have h := Nat.dvd_gcd ha' hb'
  rw [q.reduced] at h
  omega

def leftSet (m : ℕ) : Finset ℚ :=
  insert (1/2) ((Finset.Icc (m : ℤ) (2*(m : ℤ)-1)).image fun a => frac a (2*a+1))

theorem leftSet_card (m : ℕ) (hm : 1 ≤ m) : (leftSet m).card ≤ m+1 := by
  unfold leftSet
  refine (Finset.card_insert_le _ _).trans ?_
  have h := Finset.card_image_le (s := Finset.Icc (m:ℤ) (2*(m:ℤ)-1))
    (f := fun a => frac a (2*a+1))
  have he : (Finset.Icc (m:ℤ) (2*(m:ℤ)-1)).card = m := by
    rw [Int.card_Icc]
    omega
  omega

theorem left_classify (m : ℕ) (hm : 1 ≤ m) (q : ℚ)
    (hq : IsFarey (4*m) q)
    (hl : frac (2*(m:ℤ)-1) (4*(m:ℤ)) < q)
    (hr : q < frac (2*(m:ℤ)) (4*(m:ℤ)-1)) :
    q ∈ leftSet m := by
  let a : ℤ := q.num
  let b : ℤ := q.den
  have ha : 0 ≤ a := Rat.num_nonneg.mpr hq.1
  have hb : 0 < b := by dsimp [b]; exact_mod_cast q.pos
  have hmZ : (1:ℤ) ≤ m := by exact_mod_cast hm
  have hn : b ≤ 4*(m:ℤ) := by dsimp [b]; exact_mod_cast hq.2.2
  have hqeq : q = frac a b := by
    simpa [frac,a,b] using q.num_div_den.symm
  rw [hqeq] at hl hr
  unfold frac at hl hr
  have hL := (div_lt_div_iff₀ (by exact_mod_cast (show 0 < 4*(m:ℤ) by omega)) (by exact_mod_cast hb)).mp hl
  have hR := (div_lt_div_iff₀ (by exact_mod_cast hb) (by exact_mod_cast (show 0 < 4*(m:ℤ)-1 by omega))).mp hr
  have hL' : (2*(m:ℤ)-1)*b < a*(4*(m:ℤ)) := by exact_mod_cast hL
  have hR' : a*(4*(m:ℤ)-1) < 2*(m:ℤ)*b := by exact_mod_cast hR
  have hk1 : b-2*a < 2 := by
    by_contra! h
    nlinarith [mul_nonneg (show 0 ≤ (m:ℤ) by omega) (show 0 ≤ b-2*a-2 by omega)]
  have hk2 : -1 ≤ b-2*a := by
    by_contra! h
    nlinarith [mul_nonneg (show 0 ≤ 4*(m:ℤ)-1 by omega) (show 0 ≤ 2*a-b-2 by omega)]
  have hk : b-2*a = -1 ∨ b-2*a=0 ∨ b-2*a=1 := by omega
  rcases hk with hk|hk|hk
  · have hbb : 4*(m:ℤ)-1 < b := by nlinarith [congrArg (fun t : ℤ => (4*(m:ℤ)-1)*t) hk]
    omega
  · have he := rat_half_of_defect_zero q (by change b=2*a; omega)
    rw [he]
    exact Finset.mem_insert_self _ _
  · have hba : b=2*a+1 := by omega
    have hlow : (m:ℤ) ≤ a := by
      have hh : 2*(m:ℤ)<b := by nlinarith [congrArg (fun t : ℤ => 2*(m:ℤ)*t) hk]
      omega
    have hhi : a ≤ 2*(m:ℤ)-1 := by omega
    apply Finset.mem_insert_of_mem
    apply Finset.mem_image.mpr
    exact ⟨a,Finset.mem_Icc.mpr ⟨hlow,hhi⟩,by rw [← hba,← hqeq]⟩

theorem upper_left_pair (m : ℕ) (hm : 1 ≤ m) :
    BadPair (4*m) (frac (2*(m:ℤ)-1) (4*(m:ℤ)))
      (frac (2*(m:ℤ)) (4*(m:ℤ)-1)) := by
  have h : (1:ℤ) ≤ m := by exact_mod_cast hm
  apply bad_frac <;> try omega
  · apply coprime_of_int_unit (by omega) (by omega)
    exact ⟨-(2*(m:ℤ)+1),m,by ring⟩
  · apply coprime_of_int_unit (by omega) (by omega)
    exact ⟨2,-1,by ring⟩

theorem upper_left_count (m : ℕ) (hm : 1 ≤ m) :
    betweenCount (4*m) (frac (2*(m:ℤ)-1) (4*(m:ℤ)))
      (frac (2*(m:ℤ)) (4*(m:ℤ)-1)) ≤ m+1 := by
  have hs : {q : ℚ | IsFarey (4*m) q ∧
      frac (2*(m:ℤ)-1) (4*(m:ℤ)) < q ∧
      q < frac (2*(m:ℤ)) (4*(m:ℤ)-1)} ⊆ ↑(leftSet m) := by
    rintro q ⟨hq,hl,hr⟩
    exact left_classify m hm q hq hl hr
  unfold betweenCount
  exact (Set.ncard_le_ncard hs (leftSet m).finite_toSet).trans (by
    rw [Set.ncard_coe_finset]; exact leftSet_card m hm)

theorem f_le_U_zero (m : ℕ) (hm : 1 ≤ m) : f (4*m) ≤ U (4*m) := by
  obtain ⟨h1,h2,h3,h4⟩ := upper_left_pair m hm
  have hs : f (4*m) ≤ betweenCount (4*m) (frac (2*(m:ℤ)-1) (4*(m:ℤ)))
      (frac (2*(m:ℤ)) (4*(m:ℤ)-1)) := by
    apply csInf_le (OrderBot.bddBelow _)
    exact ⟨_,_,h1,h2,h3,h4,rfl⟩
  have h := upper_left_count m hm
  have he : U (4*m) = m+1 := by simp [U]
  rw [he]
  exact hs.trans h

#print axioms upper_left_pair
#print axioms left_classify
#print axioms upper_left_count
#print axioms f_le_U_zero

end Erdos1005
