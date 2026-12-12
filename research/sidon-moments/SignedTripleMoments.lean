import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# A finite fourth-moment obstruction to Sidon saturation

Original formalization by Sven Hardy Benson, with AI assistance, 2026.
Licensed under Apache-2.0; see the repository LICENSE.

Distributions are explicit lists of rational (weight, value) pairs.
The expectation is a literal finite recursive sum. Independence means the
three nested sums in tripleExpect; it is not an unproved hypothesis.
The Sidon covering and quantitative approximation bridges remain separate.
-/

namespace SidonSaturation

/-- A literal finite weighted sum. -/
def expect : List (ℚ × ℚ) → (ℚ → ℚ) → ℚ
  | [], _ => 0
  | (w, x) :: xs, f => w * f x + expect xs f

theorem expect_zero (D : List (ℚ × ℚ)) : expect D (fun _ => 0) = 0 := by
  induction D with
  | nil => rfl
  | cons a D ih => simp [expect, ih]

theorem expect_add (D : List (ℚ × ℚ)) (f g : ℚ → ℚ) :
    expect D (fun x => f x + g x) = expect D f + expect D g := by
  induction D with
  | nil => simp [expect]
  | cons a D ih => simp only [expect, ih]; ring

theorem expect_sub (D : List (ℚ × ℚ)) (f g : ℚ → ℚ) :
    expect D (fun x => f x - g x) = expect D f - expect D g := by
  induction D with
  | nil => simp [expect]
  | cons a D ih => simp only [expect, ih]; ring

theorem expect_mul_left (D : List (ℚ × ℚ)) (c : ℚ) (f : ℚ → ℚ) :
    expect D (fun x => c * f x) = c * expect D f := by
  induction D with
  | nil => simp [expect]
  | cons a D ih => simp only [expect, ih]; ring

theorem expect_mul_right (D : List (ℚ × ℚ)) (c : ℚ) (f : ℚ → ℚ) :
    expect D (fun x => f x * c) = expect D f * c := by
  induction D with
  | nil => simp [expect]
  | cons a D ih => simp only [expect, ih]; ring

theorem expect_const (D : List (ℚ × ℚ)) (c : ℚ) :
    expect D (fun _ => c) = c * expect D (fun _ => 1) := by
  induction D with
  | nil => simp [expect]
  | cons a D ih => simp only [expect, ih]; ring

theorem expect_const_of_mass (D : List (ℚ × ℚ))
    (hmass : expect D (fun _ => 1) = 1) (c : ℚ) :
    expect D (fun _ => c) = c := by
  rw [expect_const, hmass, mul_one]

theorem expect_congr (D : List (ℚ × ℚ)) (f g : ℚ → ℚ)
    (h : ∀ x, f x = g x) : expect D f = expect D g := by
  congr 1
  exact funext h

theorem expect_nonneg (D : List (ℚ × ℚ))
    (hw : ∀ p ∈ D, 0 ≤ p.1) (f : ℚ → ℚ) (hf : ∀ x, 0 ≤ f x) :
    0 ≤ expect D f := by
  induction D with
  | nil => simp [expect]
  | cons a D ih =>
    have ha : 0 ≤ a.1 := hw a (by simp)
    have hD : ∀ p ∈ D, 0 ≤ p.1 := by
      intro p hp
      exact hw p (by simp [hp])
    exact add_nonneg (mul_nonneg ha (hf a.2)) (ih hD)

/-- Independent sampling of three coordinates from the same finite law. -/
def tripleExpect (D : List (ℚ × ℚ)) (f : ℚ → ℚ → ℚ → ℚ) : ℚ :=
  expect D (fun x => expect D (fun y => expect D (fun z => f x y z)))

def moment2 (D : List (ℚ × ℚ)) : ℚ := expect D (fun x => x ^ 2)
def moment4 (D : List (ℚ × ℚ)) : ℚ := expect D (fun x => x ^ 4)

theorem moment2_nonneg (D : List (ℚ × ℚ))
    (hw : ∀ p ∈ D, 0 ≤ p.1) : 0 ≤ moment2 D :=
  expect_nonneg D hw _ (fun x => sq_nonneg x)

/-- The elementary fourth/second-moment inequality, from a sum of squares. -/
theorem moment2_sq_le_moment4 (D : List (ℚ × ℚ))
    (hw : ∀ p ∈ D, 0 ≤ p.1) (hmass : expect D (fun _ => 1) = 1) :
    moment2 D ^ 2 ≤ moment4 D := by
  have hnonneg := expect_nonneg D hw (fun x => (x ^ 2 - moment2 D) ^ 2)
    (fun x => sq_nonneg _)
  have hexpand : expect D (fun x => (x ^ 2 - moment2 D) ^ 2) =
      moment4 D - moment2 D ^ 2 := by
    calc
      _ = expect D (fun x => x ^ 4 - (2 * moment2 D) * x ^ 2 + moment2 D ^ 2) := by
        apply expect_congr
        intro x
        ring
      _ = _ := by
        rw [expect_add, expect_sub, expect_mul_left, expect_const, hmass]
        simp only [moment2, moment4]
        ring
  rw [hexpand] at hnonneg
  linarith

theorem centered_signedTriple_moment2 (D : List (ℚ × ℚ))
    (hmass : expect D (fun _ => 1) = 1)
    (hcenter : expect D (fun x => x) = 0) :
    tripleExpect D (fun x y z => (x + y - z) ^ 2) = 3 * moment2 D := by
  unfold tripleExpect
  calc
    _ = expect D (fun x => expect D (fun y => expect D
        (fun z => x ^ 2 + y ^ 2 + z ^ 2 + 2 * x * y - (2 * x) * z - (2 * y) * z))) := by
      apply expect_congr
      intro x
      apply expect_congr
      intro y
      apply expect_congr
      intro z
      ring
    _ = _ := by
      simp only [expect_sub, expect_add, expect_mul_left, expect_mul_right,
        expect_const_of_mass D hmass, hcenter, zero_mul, mul_zero, mul_one, one_mul,
        add_zero, zero_add, sub_zero, zero_sub, moment2]
      ring

theorem centered_signedTriple_moment4 (D : List (ℚ × ℚ))
    (hmass : expect D (fun _ => 1) = 1)
    (hcenter : expect D (fun x => x) = 0) :
    tripleExpect D (fun x y z => (x + y - z) ^ 4) =
      3 * moment4 D + 18 * moment2 D ^ 2 := by
  unfold tripleExpect
  calc
    _ = expect D (fun x => expect D (fun y => expect D
        (fun z => x ^ 4 + y ^ 4 + z ^ 4 +
          4 * x ^ 3 * y + 4 * x * y ^ 3 -
          (4 * x ^ 3) * z - (4 * y ^ 3) * z -
          (4 * x) * z ^ 3 - (4 * y) * z ^ 3 +
          6 * x ^ 2 * y ^ 2 + (6 * x ^ 2) * z ^ 2 + (6 * y ^ 2) * z ^ 2 -
          (12 * x ^ 2 * y) * z - (12 * x * y ^ 2) * z +
          (12 * x * y) * z ^ 2))) := by
      apply expect_congr
      intro x
      apply expect_congr
      intro y
      apply expect_congr
      intro z
      ring
    _ = _ := by
      simp only [expect_add, expect_sub, expect_mul_left, expect_mul_right,
        expect_const_of_mass D hmass, hcenter, zero_mul, mul_zero, mul_one, one_mul,
        add_zero, zero_add, sub_zero, zero_sub, moment2, moment4]
      ring

/-- Unconditional finite kurtosis bound for a centered signed triple. -/
theorem centered_signedTriple_kurtosis (D : List (ℚ × ℚ))
    (hw : ∀ p ∈ D, 0 ≤ p.1)
    (hmass : expect D (fun _ => 1) = 1)
    (hcenter : expect D (fun x => x) = 0) :
    7 * (tripleExpect D (fun x y z => (x + y - z) ^ 2)) ^ 2 ≤
      3 * tripleExpect D (fun x y z => (x + y - z) ^ 4) := by
  rw [centered_signedTriple_moment2 D hmass hcenter,
    centered_signedTriple_moment4 D hmass hcenter]
  have h := moment2_sq_le_moment4 D hw hmass
  nlinarith

/-- Explicit rational separation from interval-like moments. -/
theorem centered_signedTriple_not_uniformLike (D : List (ℚ × ℚ))
    (hw : ∀ p ∈ D, 0 ≤ p.1)
    (hmass : expect D (fun _ => 1) = 1)
    (hcenter : expect D (fun x => x) = 0)
    (hsecond : (83 : ℚ) / 1000 ≤ tripleExpect D (fun x y z => (x + y - z) ^ 2))
    (hfourth : tripleExpect D (fun x y z => (x + y - z) ^ 4) ≤ (2 : ℚ) / 125) :
    False := by
  have hk := centered_signedTriple_kurtosis D hw hmass hcenter
  have hp : 0 ≤ tripleExpect D (fun x y z => (x + y - z) ^ 2) + 83 / 1000 := by
    linarith
  have hs := mul_nonneg (sub_nonneg.mpr hsecond) hp
  nlinarith

/-- Equality example: the symmetric two-point law attains 7/3. -/
theorem symmetricTwoPoint_sharp :
    tripleExpect [(1 / 2, -1), (1 / 2, 1)] (fun x y z => (x + y - z) ^ 2) = 3 ∧
    tripleExpect [(1 / 2, -1), (1 / 2, 1)] (fun x y z => (x + y - z) ^ 4) = 21 := by
  norm_num [tripleExpect, expect]

/-- The zero-variance boundary is included in the theorem. -/
theorem zeroPoint_boundary :
    tripleExpect [(1, 0)] (fun x y z => (x + y - z) ^ 2) = 0 ∧
    tripleExpect [(1, 0)] (fun x y z => (x + y - z) ^ 4) = 0 := by
  norm_num [tripleExpect, expect]

/-- Centering is necessary: a unit point mass at one violates the raw bound. -/
theorem uncenteredPoint_falsifier :
    ¬ (7 * (tripleExpect [(1, 1)] (fun x y z => (x + y - z) ^ 2)) ^ 2 ≤
      3 * tripleExpect [(1, 1)] (fun x y z => (x + y - z) ^ 4)) := by
  norm_num [tripleExpect, expect]

#print axioms moment2_sq_le_moment4
#print axioms centered_signedTriple_moment2
#print axioms centered_signedTriple_moment4
#print axioms centered_signedTriple_kurtosis
#print axioms centered_signedTriple_not_uniformLike
#print axioms symmetricTwoPoint_sharp
#print axioms zeroPoint_boundary
#print axioms uncenteredPoint_falsifier

end SidonSaturation
