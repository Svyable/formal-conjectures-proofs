import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace Erdos409Potential

def step (n : ℕ) : ℕ := n.totient + 1

/-- For a mixed coprime factorization, the integer square-root budget
drops by one. The +1 in the height bound is essential. -/
theorem mixed_step_height {a b k : ℕ} (ha : 1 < a) (hb : 1 < b)
    (hc : a.Coprime b) (hk : 1 ≤ k) (hn : a*b ≤ k^2+1) :
    step (a*b) ≤ (k-1)^2+1 := by
  have hta := Nat.totient_lt a ha
  have htb := Nat.totient_lt b hb
  have hmul : a.totient*b.totient ≤ (a-1)*(b-1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have he : (a-1)*(b-1) + a + b = a*b+1 := by
    have ha' : a-1+1=a := by omega
    have hb' : b-1+1=b := by omega
    nlinarith [show (a-1+1)*(b-1+1)=a*b by rw [ha',hb']]
  have hkk : k-1+1=k := by omega
  have hbound : (a-1)*(b-1) ≤ (k-1)^2 := by
    by_cases h : a+b ≤ 2*k
    · have h1 : a-1+b-1 ≤ 2*(k-1) := by omega
      have h2 : (a-1)+(b-1) ≤ 2*(k-1) := by omega
      nlinarith [sq_nonneg ((a : ℤ)-(b : ℤ)),
        Nat.mul_le_mul h2 h2]
    · nlinarith
  rw [step,Nat.totient_mul hc]
  omega

/-- Every nonprime integer at least two is a proper prime power or a
product of coprime factors both exceeding one. -/
theorem composite_split (n : ℕ) (hn : 2 ≤ n) (hp : ¬ n.Prime) :
    (∃ p e : ℕ, p.Prime ∧ 2 ≤ e ∧ n=p^e) ∨
      ∃ a b : ℕ, 1<a ∧ 1<b ∧ a.Coprime b ∧ n=a*b := by
  revert hn hp
  refine Nat.recOnPrimeCoprime ?_ ?_ ?_ n
  · omega
  · intro p e hp hn hnp
    left
    refine ⟨p,e,hp,?_,rfl⟩
    cases e with
    | zero => simp at hn
    | succ e =>
      cases e with
      | zero => exact False.elim (hnp (by simpa using hp))
      | succ e => omega
  · intro a b ha hb hc _ _ _ _
    exact Or.inr ⟨a,b,ha,hb,hc,rfl⟩

theorem step_decreases {n : ℕ} (hn : 2 ≤ n) (hp : ¬ n.Prime) :
    2 ≤ step n ∧ step n < n := by
  have hpos := Nat.totient_pos.mpr (show 0 < n by omega)
  have hlt := Nat.totient_lt n (by omega)
  have hne : n.totient ≠ n-1 := fun h =>
    hp ((Nat.totient_eq_iff_prime (by omega)).mp h)
  unfold step
  omega

/-- Exact amortized count: a mixed step spends one height unit, a proper
prime-power step spends its own slot in E. No uniform distribution
assumption about the orbit is made. -/
theorem iterations_le_height_add_exceptions (n k : ℕ) (E : Finset ℕ)
    (hn : 2 ≤ n) (hk : 1 ≤ k) (hheight : n ≤ k^2+1)
    (hE : ∀ p e : ℕ, p.Prime → 2 ≤ e → p^e ≤ n → p^e ∈ E) :
    ∃ i ≤ k+E.card, ((step^[i]) n).Prime := by
  induction n using Nat.strong_induction_on generalizing k E with
  | h n ih =>
    by_cases hp : n.Prime
    · exact ⟨0,by omega,by simpa using hp⟩
    obtain ⟨hlo,hdec⟩ := step_decreases hn hp
    rcases composite_split n hn hp with ⟨p,e,hp',he,rfl⟩ | ⟨a,b,ha,hb,hc,rfl⟩
    · have hm : p^e ∈ E := hE p e hp' he le_rfl
      have hcover : ∀ q f : ℕ, q.Prime → 2 ≤ f →
          q^f ≤ step (p^e) → q^f ∈ E.erase (p^e) := by
        intro q f hq hf hqf
        exact Finset.mem_erase.mpr ⟨by omega,hE q f hq hf (by omega)⟩
      obtain ⟨i,hi,hip⟩ := ih _ hdec k (E.erase (p^e)) hlo hk
        (by omega) hcover
      have hcard := Finset.card_erase_of_mem hm
      have hpos : 0 < E.card := Finset.card_pos.mpr ⟨_,hm⟩
      refine ⟨i+1,by omega,?_⟩
      rw [Function.iterate_succ_apply]
      exact hip
    · have hstep := mixed_step_height ha hb hc hk hheight
      have hk' : 1 ≤ k-1 := by
        by_contra hh
        have he : k=1 := by omega
        subst k
        norm_num at hstep
        omega
      obtain ⟨i,hi,hip⟩ := ih _ hdec (k-1) E hlo hk' hstep
        (fun p e hp' he hle => hE p e hp' he (by omega))
      refine ⟨i+1,by omega,?_⟩
      rw [Function.iterate_succ_apply]
      exact hip

#print axioms mixed_step_height
#print axioms composite_split
#print axioms step_decreases
#print axioms iterations_le_height_add_exceptions

/-- Canonical set of composite prime powers at most n. -/
noncomputable def exceptions (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (n+1)).filter
    (fun m => ∃ p e : ℕ, p.Prime ∧ 2 ≤ e ∧ m=p^e)

/-- Unconditional finite upper bound for the first-prime hitting time. -/
theorem exists_prime_iterate_le (n : ℕ) (hn : 2 ≤ n) :
    ∃ i ≤ (n-2).sqrt+1+(exceptions n).card, ((step^[i]) n).Prime := by
  classical
  have h : n-2 < ((n-2).sqrt+1)^2 := by
    simpa only [Nat.succ_eq_add_one] using Nat.lt_succ_sqrt' (n-2)
  refine iterations_le_height_add_exceptions n ((n-2).sqrt+1) (exceptions n)
    hn (by omega) (by omega) ?_
  intro p e hp he hle
  unfold exceptions
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),p,e,hp,he,rfl⟩

/-- Transfer the existential bound to the exact least-iterate definition
used by Formal Conjectures #409. -/
theorem least_prime_iterate_le (n c : ℕ) (hn : 2 ≤ n)
    (hc : IsLeast {i | ((step^[i]) n).Prime} c) :
    c ≤ (n-2).sqrt+1+(exceptions n).card := by
  obtain ⟨i,hi,hp⟩ := exists_prime_iterate_le n hn
  exact le_trans (hc.2 hp) hi

#print axioms exists_prime_iterate_le
#print axioms least_prime_iterate_le

end Erdos409Potential
