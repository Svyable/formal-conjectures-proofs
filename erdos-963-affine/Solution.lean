module

public import Mathlib

@[expose] public section

/-! Free variant inspired by Erdős 963. Finite indexed subsets, not the
original open extremal theorem. A two-coordinate collision is permanent;
a distinct affine collision can occur at most once. -/
namespace Erdos963Affine

open Finset

def A (a : ι → ℕ) (s : Finset ι) : ℕ := ∑ i ∈ s, a i
def encode (a b : ι → ℕ) (t : ℕ) (s : Finset ι) : ℕ :=
  ∑ i ∈ s, (a i + t * b i)

theorem encode_eq (a b : ι → ℕ) (t : ℕ) (s : Finset ι) :
    encode a b t s = A a s + t * A b s := by
  simp [encode, A, Finset.sum_add_distrib, Finset.mul_sum]

/-- No carry in the low coordinate. The strict bound is essential. -/
theorem radix_eq_iff (x y p q t : ℕ) (hx : x < t) (hy : y < t) :
    x + t*p = y + t*q ↔ x = y ∧ p = q := by
  constructor
  · intro h
    have hh := congrArg (fun z : ℕ => z % t) h
    have hxy : x = y := by
      simpa [Nat.add_mod, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using hh
    have hpq : t*p = t*q := by omega
    exact ⟨hxy, Nat.eq_of_mul_eq_mul_left (by omega) hpq⟩
  · rintro ⟨rfl,rfl⟩
    rfl

/-- Two distinct evaluations determine the coefficients. -/
theorem two_points (x y p q t u : ℕ) (hne : t ≠ u)
    (ht : x + t*p = y + t*q) (hu : x + u*p = y + u*q) :
    x = y ∧ p = q := by
  have ht' : (x : ℤ) + (t : ℤ)*(p : ℤ) = (y : ℤ) + (t : ℤ)*(q : ℤ) := by
    exact_mod_cast ht
  have hu' : (x : ℤ) + (u : ℤ)*(p : ℤ) = (y : ℤ) + (u : ℤ)*(q : ℤ) := by
    exact_mod_cast hu
  have hprod : ((t : ℤ)-(u : ℤ))*((p : ℤ)-(q : ℤ)) = 0 := by
    linear_combination ht' - hu'
  have hpq : p = q := by
    rcases mul_eq_zero.mp hprod with h | h
    · exfalso
      apply hne
      exact_mod_cast (sub_eq_zero.mp h)
    · exact_mod_cast (sub_eq_zero.mp h)
  subst q
  exact ⟨Nat.add_right_cancel ht, rfl⟩

/-- A finite indexed family is dissociated when its subset-sum map is injective. -/
def IndexedDissociated (a b : ι → ℕ) (t : ℕ) : Prop :=
  Function.Injective (encode a b t)

/-- The two-coordinate obstruction is independent of the evaluation parameter. -/
def PairDissociated (a b : ι → ℕ) : Prop :=
  ∀ s u : Finset ι, A a s = A a u → A b s = A b u → s = u

theorem sum_le_total [Fintype ι] (a : ι → ℕ) (s : Finset ι) :
    A a s ≤ A a (univ : Finset ι) := by
  classical
  unfold A
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)

/-- Exact free-variant resolution: at all safe parameters, a scalar
evaluation has precisely the permanent two-coordinate collisions. -/
theorem safe_iff [Fintype ι] (a b : ι → ℕ) (t : ℕ)
    (ht : A a (univ : Finset ι) < t) :
    IndexedDissociated a b t ↔ PairDissociated a b := by
  constructor
  · intro h s u ha hb
    apply h
    rw [encode_eq, encode_eq, ha, hb]
  · intro h s u he
    rw [encode_eq, encode_eq] at he
    have hs := lt_of_le_of_lt (sum_le_total a s) ht
    have hu := lt_of_le_of_lt (sum_le_total a u) ht
    obtain ⟨ha,hb⟩ := (radix_eq_iff _ _ _ _ _ hs hu).mp he
    exact h s u ha hb

theorem collision_two_points (a b : ι → ℕ) (s u : Finset ι) (t v : ℕ)
    (hne : t ≠ v) (ht : encode a b t s = encode a b t u)
    (hv : encode a b v s = encode a b v u) :
    A a s = A a u ∧ A b s = A b u := by
  rw [encode_eq, encode_eq] at ht hv
  exact two_points _ _ _ _ _ _ hne ht hv

theorem permanent_collision (a b : ι → ℕ) (s u : Finset ι)
    (ha : A a s = A a u) (hb : A b s = A b u) :
    ∀ t, encode a b t s = encode a b t u := by
  intro t
  rw [encode_eq, encode_eq, ha, hb]

/-- Boundary counterexample to allowing t = total low coordinate. -/
theorem boundary_falsifier : ¬ IndexedDissociated (![1,0] : Fin 2 → ℕ)
    (![0,1] : Fin 2 → ℕ) 1 := by
  intro h
  have he : encode (![1,0] : Fin 2 → ℕ) (![0,1] : Fin 2 → ℕ) 1
      ({0} : Finset (Fin 2)) =
      encode (![1,0] : Fin 2 → ℕ) (![0,1] : Fin 2 → ℕ) 1 {1} := by decide
  have hn : ({0} : Finset (Fin 2)) ≠ {1} := by decide
  exact hn (h he)

/-- Translations cannot remove a balanced pair-sum relation. -/
theorem balanced_falsifier : ∀ t : ℕ,
    ¬ IndexedDissociated (![0,1,2,3] : Fin 4 → ℕ) (fun _ => 1) t := by
  intro t h
  have he := permanent_collision (![0,1,2,3] : Fin 4 → ℕ) (fun _ => 1)
    ({0,3} : Finset (Fin 4)) {1,2} (by decide) (by decide) t
  have hn : ({0,3} : Finset (Fin 4)) ≠ {1,2} := by decide
  exact hn (h he)

/-- Moving the last intercept by one removes every permanent collision. -/
theorem perturbation_pair : PairDissociated (![0,1,2,4] : Fin 4 → ℕ) (fun _ => 1) := by
  unfold PairDissociated A
  decide

theorem positive_perturbation (t : ℕ) (ht : 7 < t) :
    IndexedDissociated (![0,1,2,4] : Fin 4 → ℕ) (fun _ => 1) t := by
  apply (safe_iff _ _ _ ?_).mpr perturbation_pair
  exact lt_of_eq_of_lt (by decide : A (![0,1,2,4] : Fin 4 → ℕ) univ = 7) ht

end Erdos963Affine

#print axioms Erdos963Affine.encode_eq
#print axioms Erdos963Affine.radix_eq_iff
#print axioms Erdos963Affine.two_points
#print axioms Erdos963Affine.sum_le_total
#print axioms Erdos963Affine.safe_iff
#print axioms Erdos963Affine.collision_two_points
#print axioms Erdos963Affine.permanent_collision
#print axioms Erdos963Affine.boundary_falsifier
#print axioms Erdos963Affine.balanced_falsifier
#print axioms Erdos963Affine.perturbation_pair
#print axioms Erdos963Affine.positive_perturbation
