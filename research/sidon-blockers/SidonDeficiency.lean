import SidonBlockers

/-!
# Ordered covering deficiency for maximal strong Sidon sets

For a finite ambient set U and an inclusion-maximal strong Sidon subset A,
the ordered signed-triple multiplicity has total deficiency below two at most
twice the number of ordered distinct pairs in A. No asymptotic assumption.
-/

open Finset
open scoped BigOperators

namespace SidonDeficiency

def tripleValue (p : ℤ × (ℤ × ℤ)) : ℤ :=
  p.1 + p.2.1 - p.2.2

def diagonalValue (p : ℤ × ℤ) : ℤ := 2 * p.1 - p.2

def midpointValue (p : ℤ × ℤ) : ℤ := (p.1 + p.2) / 2

def tripleFiber (A : Finset ℤ) (t : ℤ) : Finset (ℤ × (ℤ × ℤ)) :=
  (A ×ˢ (A ×ˢ A)).filter (fun p => tripleValue p = t)

def diagonalFiber (A : Finset ℤ) (t : ℤ) : Finset (ℤ × ℤ) :=
  A.offDiag.filter (fun p => diagonalValue p = t)

def midpointFiber (A : Finset ℤ) (t : ℤ) : Finset (ℤ × ℤ) :=
  A.offDiag.filter (fun p => midpointValue p = t)

def tripleCount (A : Finset ℤ) (t : ℤ) : ℕ := (tripleFiber A t).card

def deficiency (U A : Finset ℤ) : ℕ :=
  ∑ t ∈ U, (2 - tripleCount A t)

private theorem one_le_card_of_mem {α : Type*} [DecidableEq α]
    {s : Finset α} {x : α} (hx : x ∈ s) : 1 ≤ s.card :=
  Finset.one_le_card.mpr ⟨x, hx⟩

private theorem two_le_card_of_mem_ne {α : Type*} [DecidableEq α]
    {s : Finset α} {x y : α} (hx : x ∈ s) (hy : y ∈ s) (hne : x ≠ y) :
    2 ≤ s.card := by
  have h := Finset.one_lt_card.mpr ⟨x, hx, y, hy, hne⟩
  omega

private theorem triple_mem {A : Finset ℤ} {t a b c : ℤ}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (h : a + b - c = t) :
    (a, b, c) ∈ tripleFiber A t := by
  unfold tripleFiber
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨ha, Finset.mem_product.mpr ⟨hb,hc⟩⟩, h⟩

private theorem two_triples {A : Finset ℤ} {t a b c : ℤ}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hne : a ≠ b)
    (h : a + b - c = t) : 2 ≤ tripleCount A t := by
  unfold tripleCount
  apply two_le_card_of_mem_ne (triple_mem ha hb hc h)
    (triple_mem hb ha hc (by omega))
  intro he
  exact hne (congrArg Prod.fst he)

private theorem diagonal_charge {A : Finset ℤ} {t a c : ℤ}
    (ha : a ∈ A) (hc : c ∈ A) (hne : a ≠ c) (h : 2 * a - c = t) :
    1 ≤ (diagonalFiber A t).card := by
  apply one_le_card_of_mem (x := (a,c))
  unfold diagonalFiber
  exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨ha,hc,hne⟩, h⟩

private theorem midpoint_charge {A : Finset ℤ} {t a b : ℤ}
    (ha : a ∈ A) (hb : b ∈ A) (hne : a ≠ b) (h : 2 * t = a + b) :
    2 ≤ (midpointFiber A t).card := by
  have h₁ : (a,b) ∈ midpointFiber A t := by
    unfold midpointFiber
    refine Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨ha,hb,hne⟩, ?_⟩
    change (a+b)/2 = t
    omega
  have h₂ : (b,a) ∈ midpointFiber A t := by
    unfold midpointFiber
    refine Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hb,ha,Ne.symm hne⟩, ?_⟩
    change (b+a)/2 = t
    omega
  apply two_le_card_of_mem_ne h₁ h₂
  intro he
  exact hne (congrArg Prod.fst he)

/-- Pointwise charging: two ordered triples, one diagonal charge, or two
ordered midpoint charges account for every ambient point. -/
theorem deficiency_pointwise (U A : Finset ℤ)
    (hmax : SidonBlockers.MaximalStrongSidonIn (fun x => x ∈ U) (fun x => x ∈ A))
    (hm : 2 ≤ A.card) (t : ℤ) (ht : t ∈ U) :
    2 - tripleCount A t ≤ (diagonalFiber A t).card + (midpointFiber A t).card := by
  rcases SidonBlockers.maximal_coverage _ _ hmax t ht with hin | htr | hmid
  · change t ∈ A at hin
    obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp (show 1 < A.card by omega)
    have hex : ∃ z ∈ A, t ≠ z := by
      by_cases h : t = a
      · exact ⟨b,hb,by omega⟩
      · exact ⟨a,ha,h⟩
    obtain ⟨z,hz,htz⟩ := hex
    have htwo := two_triples hin hz hz htz (show t + z - z = t by omega)
    omega
  · obtain ⟨a,b,c,ha,hb,hc,he⟩ := htr
    change a ∈ A at ha
    change b ∈ A at hb
    change c ∈ A at hc
    by_cases hab : a = b
    · subst b
      by_cases hac : a = c
      · subst c
        have htA : t ∈ A := by
          have htEq : t = a := by omega
          simpa only [htEq] using ha
        obtain ⟨d,hd,e,he',hde⟩ := Finset.one_lt_card.mp (show 1 < A.card by omega)
        have hex : ∃ z ∈ A, t ≠ z := by
          by_cases h : t = d
          · exact ⟨e,he',by omega⟩
          · exact ⟨d,hd,h⟩
        obtain ⟨z,hz,htz⟩ := hex
        have htwo := two_triples htA hz hz htz (show t + z - z = t by omega)
        omega
      · have h₁ : 1 ≤ tripleCount A t :=
          one_le_card_of_mem (triple_mem ha ha hc (by omega))
        have h₂ := diagonal_charge ha hc hac (show 2*a-c=t by omega)
        omega
    · have htwo := two_triples ha hb hc hab (show a+b-c=t by omega)
      omega
  · obtain ⟨a,b,ha,hb,hab,he⟩ := hmid
    change a ∈ A at ha
    change b ∈ A at hb
    have htwo := midpoint_charge ha hb hab he
    omega

private theorem sum_fibers_le {α : Type*} [DecidableEq α] (s : Finset α)
    (U : Finset ℤ) (g : α → ℤ) :
    (∑ t ∈ U, (s.filter (fun p => g p = t)).card) ≤ s.card := by
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  exact Finset.card_filter_le _ _

/-- Exact finite deficiency inequality, for every finite ambient set.
For U = Icc 1 N this is the interval inequality with actual ordered counts. -/
theorem maximal_deficiency_le (U A : Finset ℤ)
    (hmax : SidonBlockers.MaximalStrongSidonIn (fun x => x ∈ U) (fun x => x ∈ A))
    (hm : 2 ≤ A.card) :
    deficiency U A ≤ 2 * A.card * (A.card - 1) := by
  have hd : (∑ t ∈ U, (diagonalFiber A t).card) ≤ A.offDiag.card :=
    sum_fibers_le A.offDiag U diagonalValue
  have hp : (∑ t ∈ U, (midpointFiber A t).card) ≤ A.offDiag.card :=
    sum_fibers_le A.offDiag U midpointValue
  calc
    deficiency U A ≤ ∑ t ∈ U, ((diagonalFiber A t).card + (midpointFiber A t).card) := by
      unfold deficiency
      exact Finset.sum_le_sum (fun t ht => deficiency_pointwise U A hmax hm t ht)
    _ = (∑ t ∈ U, (diagonalFiber A t).card) +
        (∑ t ∈ U, (midpointFiber A t).card) := Finset.sum_add_distrib
    _ ≤ A.offDiag.card + A.offDiag.card := Nat.add_le_add hd hp
    _ = 2 * A.card * (A.card - 1) := by
      rw [Finset.offDiag_card, Nat.mul_assoc, Nat.mul_sub_left_distrib, Nat.mul_one]
      omega

/-- An explicit finite cardinal lower bound, without any extra analytic input. -/
theorem maximal_card_bound (U A : Finset ℤ)
    (hmax : SidonBlockers.MaximalStrongSidonIn (fun x => x ∈ U) (fun x => x ∈ A))
    (hm : 2 ≤ A.card) :
    2 * U.card ≤ A.card ^ 3 + 2 * A.card * (A.card - 1) := by
  have ht : (∑ t ∈ U, tripleCount A t) ≤ A.card * (A.card * A.card) := by
    unfold tripleCount tripleFiber
    simpa only [Finset.card_product] using sum_fibers_le (A ×ˢ (A ×ˢ A)) U tripleValue
  have hd := maximal_deficiency_le U A hmax hm
  have hsum : (∑ t ∈ U, (2 : ℕ)) ≤
      ∑ t ∈ U, (tripleCount A t + (2 - tripleCount A t)) :=
    Finset.sum_le_sum (fun t _ => by omega)
  rw [Finset.sum_add_distrib] at hsum
  change (∑ t ∈ U, (2 : ℕ)) ≤ (∑ t ∈ U, tripleCount A t) + deficiency U A at hsum
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  calc
    2 * U.card = U.card * 2 := Nat.mul_comm _ _
    _ ≤ (∑ t ∈ U, tripleCount A t) + deficiency U A := hsum
    _ ≤ A.card * (A.card * A.card) + 2 * A.card * (A.card - 1) :=
      Nat.add_le_add ht hd
    _ = A.card ^ 3 + 2 * A.card * (A.card - 1) := by ring

#print axioms deficiency_pointwise
#print axioms maximal_deficiency_le
#print axioms maximal_card_bound

end SidonDeficiency
