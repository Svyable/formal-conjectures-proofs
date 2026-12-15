import Mathlib

/-!
# Affine rigidity of Pasch configurations in weak Sidon sets

A Pasch configuration consists of the four triples 012, 034, 513, 524.
The four midpoint choices are not prescribed. For six distinct real points
whose unordered distinct-entry sums are distinct, the range must be a
nondegenerate affine image of {0,4,7,8,9,14}.

The finite orientation classification below is checked by Lean linear
arithmetic over arbitrary reals, not by a numerical search assumption.
-/

set_option autoImplicit false
set_option maxHeartbeats 0

namespace Erdos757.PaschRigidity

def IsAP (a b c : ℝ) : Prop :=
  2*a = b+c ∨ 2*b = a+c ∨ 2*c = a+b

def Pasch (x : Fin 6 → ℝ) : Prop :=
  IsAP (x 0) (x 1) (x 2) ∧ IsAP (x 0) (x 3) (x 4) ∧
  IsAP (x 5) (x 1) (x 3) ∧ IsAP (x 5) (x 2) (x 4)

/-- The labeled finite restriction of the standard weak Sidon property. -/
def WeakSix (x : Fin 6 → ℝ) : Prop :=
  ∀ i j k l : Fin 6, i < j → k < l → (i,j) ≠ (k,l) →
    x i + x j ≠ x k + x l

def template (i : Fin 6) : ℝ := (![0,4,7,8,9,14] : Fin 6 → ℝ) i

/-- Equality of actual ranges, not just a necessary equation or a subset. -/
def AffinePasch (x : Fin 6 → ℝ) : Prop :=
  ∃ u v : ℝ, v ≠ 0 ∧ Set.range x = Set.range (fun i : Fin 6 => u + v * template i)

private theorem shape_of_surj (x : Fin 6 → ℝ) (u v : ℝ) (σ : Fin 6 → Fin 6)
    (hv : v ≠ 0) (hs : Function.Surjective σ)
    (heq : ∀ i, x i = u + v * template (σ i)) : AffinePasch x := by
  refine ⟨u,v,hv,?_⟩
  ext y
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨σ i,(heq i).symm⟩
  · rintro ⟨i,rfl⟩
    obtain ⟨j,hj⟩ := hs i
    exact ⟨j, by rw [heq j,hj]⟩

/-- Every Pasch in a weak Sidon set has exactly one affine shape.
There are 81 midpoint orientation systems: 33 force coincident vertices,
24 force equal distinct-entry sums, and 24 give the displayed affine orbit.
All cases are discharged using the original four equations. -/
theorem pasch_affine_rigidity (x : Fin 6 → ℝ) (hinj : Function.Injective x)
    (hweak : WeakSix x) (hpasch : Pasch x) : AffinePasch x := by
  obtain ⟨h1,h2,h3,h4⟩ := hpasch
  unfold IsAP at h1 h2 h3 h4
  rcases h1 with h1 | h1 | h1 <;>
    rcases h2 with h2 | h2 | h2 <;>
    rcases h3 with h3 | h3 | h3 <;>
    rcases h4 with h4 | h4 | h4
  -- midpoint labels: 0, 0, 5, 5
  · exfalso
    exact (by decide : (0 : Fin 6) ≠ 5)
      (hinj (by linarith only [h1,h2,h3,h4]))
  -- midpoint labels: 0, 0, 5, 2
  · exfalso
    exact hweak 1 2 3 4 (by decide) (by decide) (by decide)
      (by linarith only [h1,h2,h3,h4])
  -- midpoint labels: 0, 0, 5, 4
  · exfalso
    exact hweak 1 2 3 4 (by decide) (by decide) (by decide)
      (by linarith only [h1,h2,h3,h4])
  -- midpoint labels: 0, 0, 1, 5
  · exfalso
    exact hweak 1 2 3 4 (by decide) (by decide) (by decide)
      (by linarith only [h1,h2,h3,h4])
  -- midpoint labels: 0, 0, 1, 2
  · exfalso
    exact (by decide : (0 : Fin 6) ≠ 5)
      (hinj (by linarith only [h1,h2,h3,h4]))
  -- midpoint labels: 0, 0, 1, 4
  · exfalso
    exact (by decide : (1 : Fin 6) ≠ 4)
      (hinj (by linarith only [h1,h2,h3,h4]))
  -- midpoint labels: 0, 0, 3, 5
  · exfalso
    exact hweak 1 2 3 4 (by decide) (by decide) (by decide)
      (by linarith only [h1,h2,h3,h4])
  -- midpoint labels: 0, 0, 3, 2
  · exfalso
    exact (by decide : (1 : Fin 6) ≠ 4)
      (hinj (by linarith only [h1,h2,h3,h4]))
  -- midpoint labels: 0, 0, 3, 4
  · exfalso
    exact (by decide : (0 : Fin 6) ≠ 5)
      (hinj (by linarith only [h1,h2,h3,h4]))
  -- midpoint labels: 0, 3, 5, 5
  · exfalso
    exact hweak 0 1 2 3 (by decide) (by decide) (by decide)
      (by linarith only [h1,h2,h3,h4])
  -- midpoint labels: 0, 3, 5, 2
  · exfalso
    exact (by decide : (0 : Fin 6) ≠ 5)
      (hinj (by linarith only [h1,h2,h3,h4]))
  -- midpoint labels: 0, 3, 5, 4
  · refine shape_of_surj x (x 1) (x 3 - x 0) ![2,0,5,3,4,1] ?_ ?_ ?_
    · exact sub_ne_zero.mpr (fun h => (by decide : (3 : Fin 6) ≠ 0) (hinj h))
    · intro j
      fin_cases j
      · exact ⟨1, rfl⟩
      · exact ⟨5, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨2, rfl⟩
    · intro t
      fin_cases t
      · change x 0 = x 1 + (x 3 - x 0) * 7
        linarith only [h1,h2,h3,h4]
      · change x 1 = x 1 + (x 3 - x 0) * 0
        linarith only [h1,h2,h3,h4]
      · change x 2 = x 1 + (x 3 - x 0) * 14
        linarith only [h1,h2,h3,h4]
      · change x 3 = x 1 + (x 3 - x 0) * 8
        linarith only [h1,h2,h3,h4]
      · change x 4 = x 1 + (x 3 - x 0) * 9
        linarith only [h1,h2,h3,h4]
      · change x 5 = x 1 + (x 3 - x 0) * 4
        linarith only [h1,h2,h3,h4]
  -- midpoint labels: 0, 3, 1, 5
  · refine shape_of_surj x (x 2) (x 1 - x 5) ![1,3,0,4,5,2] ?_ ?_ ?_
    · exact sub_ne_zero.mpr (fun h => (by decide : (1 : Fin 6) ≠ 5) (hinj h))
    · intro j
      fin_cases j
      · exact ⟨2, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨5, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
    · intro t
      fin_cases t
      · change x 0 = x 2 + (x 1 - x 5) * 4
        linarith only [h1,h2,h3,h4]
      · change x 1 = x 2 + (x 1 - x 5) * 8
        linarith only [h1,h2,h3,h4]
      · change x 2 = x 2 + (x 1 - x 5) * 0
        linarith only [h1,h2,h3,h4]
      · change x 3 = x 2 + (x 1 - x 5) * 9
        linarith only [h1,h2,h3,h4]
      · change x 4 = x 2 + (x 1 - x 5) * 14
        linarith only [h1,h2,h3,h4]
      · change x 5 = x 2 + (x 1 - x 5) * 7
        linarith only [h1,h2,h3,h4]
  -- midpoint labels: 0, 3, 1, 2
  · refine shape_of_surj x (x 4) (x 0 - x 2) ![3,4,2,1,0,5] ?_ ?_ ?_
    · exact sub_ne_zero.mpr (fun h => (by decide : (0 : Fin 6) ≠ 2) (hinj h))
    · intro j
      fin_cases j
      · exact ⟨4, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨5, rfl⟩
    · intro t
      fin_cases t
      · change x 0 = x 4 + (x 0 - x 2) * 8
        linarith only [h1,h2,h3,h4]
      · change x 1 = x 4 + (x 0 - x 2) * 9
        linarith only [h1,h2,h3,h4]
      · change x 2 = x 4 + (x 0 - x 2) * 7
        linarith only [h1,h2,h3,h4]
      · change x 3 = x 4 + (x 0 - x 2) * 4
        linarith only [h1,h2,h3,h4]
      · change x 4 = x 4 + (x 0 - x 2) * 0
        linarith only [h1,h2,h3,h4]
      · change x 5 = x 4 + (x 0 - x 2) * 14
        linarith only [h1,h2,h3,h4]
  -- midpoint labels: 0, 3, 1, 4
  · refine shape_of_surj x (x 5) (x 3 - x 4) ![4,1,5,3,2,0] ?_ ?_ ?_
    · exact sub_ne_zero.mpr (fun h => (by decide : (3 : Fin 6) ≠ 4) (hinj h))
    · intro j
      fin_cases j
      · exact ⟨5, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨2, rfl⟩
    · intro t
      fin_cases t
      · change x 0 = x 5 + (x 3 - x 4) * 9
        linarith only [h1,h2,h3,h4]
      · change x 1 = x 5 + (x 3 - x 4) * 4
        linarith only [h1,h2,h3,h4]
      · change x 2 = x 5 + (x 3 - x 4) * 14
        linarith only [h1,h2,h3,h4]
      · change x 3 = x 5 + (x 3 - x 4) * 8
        linarith only [h1,h2,h3,h4]
      · change x 4 = x 5 + (x 3 - x 4) * 7
        linarith only [h1,h2,h3,h4]
      · change x 5 = x 5 + (x 3 - x 4) * 0
        linarith only [h1,h2,h3,h4]
  -- midpoint labels: 0, 3, 3, 5
  · exfalso
    exact (by decide : (0 : Fin 6) ≠ 5)
      (hinj (by linarith only [h1,h2,h3,h4]))
  -- midpoint labels: 0, 3, 3, 2
  · exfalso
    exact hweak 0 4 1 5 (by decide) (by decide) (by decide)
      (by linarith only [h1,h2,h3,h4])
  -- midpoint labels: 0, 3, 3, 4
  · exfalso
    exact (by decide : (2 : Fin 6) ≠ 3)
      (hinj (by linarith only [h1,h2,h3,h4]))
  -- midpoint labels: 0, 4, 5, 5
  · exfalso
    exact hweak 0 2 1 4 (by decide) (by decide) (by decide)
      (by linarith only [h1,h2,h3,h4])
  -- midpoint labels: 0, 4, 5, 2
  · refine shape_of_surj x (x 1) (x 2 - x 5) ![1,0,3,5,4,2] ?_ ?_ ?_
    · exact sub_ne_zero.mpr (fun h => (by decide : (2 : Fin 6) ≠ 5) (hinj h))
    · intro j
      fin_cases j
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨5, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨3, rfl⟩
    · intro t
      fin_cases t
      · change x 0 = x 1 + (x 2 - x 5) * 4
        linarith only [h1,h2,h3,h4]
      · change x 1 = x 1 + (x 2 - x 5) * 0
        linarith only [h1,h2,h3,h4]
      · change x 2 = x 1 + (x 2 - x 5) * 8
        linarith only [h1,h2,h3,h4]
      · change x 3 = x 1 + (x 2 - x 5) * 14
        linarith only [h1,h2,h3,h4]
      · change x 4 = x 1 + (x 2 - x 5) * 9
        linarith only [h1,h2,h3,h4]
      · change x 5 = x 1 + (x 2 - x 5) * 7
        linarith only [h1,h2,h3,h4]
  -- midpoint labels: 0, 4, 5, 4
  · exfalso
    exact (by decide : (0 : Fin 6) ≠ 5)
      (hinj (by linarith only [h1,h2,h3,h4]))
  -- midpoint labels: 0, 4, 1, 5
  · exfalso
    exact (by decide : (0 : Fin 6) ≠ 5)
      (hinj (by linarith only [h1,h2,h3,h4]))
  -- midpoint labels: 0, 4, 1, 2
  · refine shape_of_surj x (x 3) (x 0 - x 1) ![3,2,4,0,1,5] ?_ ?_ ?_
    · exact sub_ne_zero.mpr (fun h => (by decide : (0 : Fin 6) ≠ 1) (hinj h))
    · intro j
      fin_cases j
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨5, rfl⟩
    · intro t
      fin_cases t
      · change x 0 = x 3 + (x 0 - x 1) * 8
        linarith only [h1,h2,h3,h4]
      · change x 1 = x 3 + (x 0 - x 1) * 7
        linarith only [h1,h2,h3,h4]
      · change x 2 = x 3 + (x 0 - x 1) * 9
        linarith only [h1,h2,h3,h4]
      · change x 3 = x 3 + (x 0 - x 1) * 0
        linarith only [h1,h2,h3,h4]
      · change x 4 = x 3 + (x 0 - x 1) * 4
        linarith only [h1,h2,h3,h4]
      · change x 5 = x 3 + (x 0 - x 1) * 14
        linarith only [h1,h2,h3,h4]
  -- midpoint labels: 0, 4, 1, 4
  · exfalso
    exact hweak 0 3 2 5 (by decide) (by decide) (by decide)
      (by linarith only [h1,h2,h3,h4])
  -- midpoint labels: 0, 4, 3, 5
  · refine shape_of_surj x (x 2) (x 4 - x 0) ![2,5,0,4,3,1] ?_ ?_ ?_
    · exact sub_ne_zero.mpr (fun h => (by decide : (4 : Fin 6) ≠ 0) (hinj h))
    · intro j
      fin_cases j
      · exact ⟨2, rfl⟩
      · exact ⟨5, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨1, rfl⟩
    · intro t
      fin_cases t
      · change x 0 = x 2 + (x 4 - x 0) * 7
        linarith only [h1,h2,h3,h4]
      · change x 1 = x 2 + (x 4 - x 0) * 14
        linarith only [h1,h2,h3,h4]
      · change x 2 = x 2 + (x 4 - x 0) * 0
        linarith only [h1,h2,h3,h4]
      · change x 3 = x 2 + (x 4 - x 0) * 9
        linarith only [h1,h2,h3,h4]
      · change x 4 = x 2 + (x 4 - x 0) * 8
        linarith only [h1,h2,h3,h4]
      · change x 5 = x 2 + (x 4 - x 0) * 4
        linarith only [h1,h2,h3,h4]
  -- midpoint labels: 0, 4, 3, 2
  · refine shape_of_surj x (x 5) (x 4 - x 3) ![4,5,1,2,3,0] ?_ ?_ ?_
    · exact sub_ne_zero.mpr (fun h => (by decide : (4 : Fin 6) ≠ 3) (hinj h))
    · intro j
      fin_cases j
      · exact ⟨5, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    · intro t
      fin_cases t
      · change x 0 = x 5 + (x 4 - x 3) * 9
        linarith only [h1,h2,h3,h4]
      · change x 1 = x 5 + (x 4 - x 3) * 14
        linarith only [h1,h2,h3,h4]
      · change x 2 = x 5 + (x 4 - x 3) * 4
        linarith only [h1,h2,h3,h4]
      · change x 3 = x 5 + (x 4 - x 3) * 7
        linarith only [h1,h2,h3,h4]
      · change x 4 = x 5 + (x 4 - x 3) * 8
        linarith only [h1,h2,h3,h4]
      · change x 5 = x 5 + (x 4 - x 3) * 0
        linarith only [h1,h2,h3,h4]
  -- midpoint labels: 0, 4, 3, 4
  · exfalso
    exact (by decide : (1 : Fin 6) ≠ 4)
      (hinj (by linarith only [h1,h2,h3,h4]))
  -- midpoint labels: 1, 0, 5, 5
  · exfalso
    exact hweak 0 3 1 4 (by decide) (by decide) (by decide)
      (by linarith only [h1,h2,h3,h4])
  -- midpoint labels: 1, 0, 5, 2
  · refine shape_of_surj x (x 3) (x 1 - x 0) ![2,3,4,0,5,1] ?_ ?_ ?_
    · exact sub_ne_zero.mpr (fun h => (by decide : (1 : Fin 6) ≠ 0) (hinj h))
    · intro j
      fin_cases j
      · exact ⟨3, rfl⟩
      · exact ⟨5, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨4, rfl⟩
    · intro t
      fin_cases t
      · change x 0 = x 3 + (x 1 - x 0) * 7
        linarith only [h1,h2,h3,h4]
      · change x 1 = x 3 + (x 1 - x 0) * 8
        linarith only [h1,h2,h3,h4]
      · change x 2 = x 3 + (x 1 - x 0) * 9
        linarith only [h1,h2,h3,h4]
      · change x 3 = x 3 + (x 1 - x 0) * 0
        linarith only [h1,h2,h3,h4]
      · change x 4 = x 3 + (x 1 - x 0) * 14
        linarith only [h1,h2,h3,h4]
      · change x 5 = x 3 + (x 1 - x 0) * 4
        linarith only [h1,h2,h3,h4]
  -- midpoint labels: 1, 0, 5, 4
  · exfalso
    exact (by decide : (0 : Fin 6) ≠ 5)
      (hinj (by linarith only [h1,h2,h3,h4]))
  -- midpoint labels: 1, 0, 1, 5
  · exfalso
    exact (by decide : (0 : Fin 6) ≠ 5)
      (hinj (by linarith only [h1,h2,h3,h4]))
  -- midpoint labels: 1, 0, 1, 2
  · exfalso
    exact (by decide : (1 : Fin 6) ≠ 4)
      (hinj (by linarith only [h1,h2,h3,h4]))
  -- midpoint labels: 1, 0, 1, 4
  · exfalso
    exact hweak 0 2 3 5 (by decide) (by decide) (by decide)
      (by linarith only [h1,h2,h3,h4])
  -- midpoint labels: 1, 0, 3, 5
  · refine shape_of_surj x (x 4) (x 3 - x 5) ![1,4,5,3,0,2] ?_ ?_ ?_
    · exact sub_ne_zero.mpr (fun h => (by decide : (3 : Fin 6) ≠ 5) (hinj h))
    · intro j
      fin_cases j
      · exact ⟨4, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨5, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    · intro t
      fin_cases t
      · change x 0 = x 4 + (x 3 - x 5) * 4
        linarith only [h1,h2,h3,h4]
      · change x 1 = x 4 + (x 3 - x 5) * 9
        linarith only [h1,h2,h3,h4]
      · change x 2 = x 4 + (x 3 - x 5) * 14
        linarith only [h1,h2,h3,h4]
      · change x 3 = x 4 + (x 3 - x 5) * 8
        linarith only [h1,h2,h3,h4]
      · change x 4 = x 4 + (x 3 - x 5) * 0
        linarith only [h1,h2,h3,h4]
      · change x 5 = x 4 + (x 3 - x 5) * 7
        linarith only [h1,h2,h3,h4]
  -- midpoint labels: 1, 0, 3, 2
  · refine shape_of_surj x (x 5) (x 1 - x 2) ![4,3,2,1,5,0] ?_ ?_ ?_
    · exact sub_ne_zero.mpr (fun h => (by decide : (1 : Fin 6) ≠ 2) (hinj h))
    · intro j
      fin_cases j
      · exact ⟨5, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨4, rfl⟩
    · intro t
      fin_cases t
      · change x 0 = x 5 + (x 1 - x 2) * 9
        linarith only [h1,h2,h3,h4]
      · change x 1 = x 5 + (x 1 - x 2) * 8
        linarith only [h1,h2,h3,h4]
      · change x 2 = x 5 + (x 1 - x 2) * 7
        linarith only [h1,h2,h3,h4]
      · change x 3 = x 5 + (x 1 - x 2) * 4
        linarith only [h1,h2,h3,h4]
      · change x 4 = x 5 + (x 1 - x 2) * 14
        linarith only [h1,h2,h3,h4]
      · change x 5 = x 5 + (x 1 - x 2) * 0
        linarith only [h1,h2,h3,h4]
  -- midpoint labels: 1, 0, 3, 4
  · refine shape_of_surj x (x 2) (x 0 - x 4) ![3,1,0,4,2,5] ?_ ?_ ?_
    · exact sub_ne_zero.mpr (fun h => (by decide : (0 : Fin 6) ≠ 4) (hinj h))
    · intro j
      fin_cases j
      · exact ⟨2, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨5, rfl⟩
    · intro t
      fin_cases t
      · change x 0 = x 2 + (x 0 - x 4) * 8
        linarith only [h1,h2,h3,h4]
      · change x 1 = x 2 + (x 0 - x 4) * 4
        linarith only [h1,h2,h3,h4]
      · change x 2 = x 2 + (x 0 - x 4) * 0
        linarith only [h1,h2,h3,h4]
      · change x 3 = x 2 + (x 0 - x 4) * 9
        linarith only [h1,h2,h3,h4]
      · change x 4 = x 2 + (x 0 - x 4) * 7
        linarith only [h1,h2,h3,h4]
      · change x 5 = x 2 + (x 0 - x 4) * 14
        linarith only [h1,h2,h3,h4]
  -- midpoint labels: 1, 3, 5, 5
  · exfalso
    exact (by decide : (0 : Fin 6) ≠ 5)
      (hinj (by linarith only [h1,h2,h3,h4]))
  -- midpoint labels: 1, 3, 5, 2
  · refine shape_of_surj x (x 4) (x 5 - x 3) ![5,4,1,2,0,3] ?_ ?_ ?_
    · exact sub_ne_zero.mpr (fun h => (by decide : (5 : Fin 6) ≠ 3) (hinj h))
    · intro j
      fin_cases j
      · exact ⟨4, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨5, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
    · intro t
      fin_cases t
      · change x 0 = x 4 + (x 5 - x 3) * 14
        linarith only [h1,h2,h3,h4]
      · change x 1 = x 4 + (x 5 - x 3) * 9
        linarith only [h1,h2,h3,h4]
      · change x 2 = x 4 + (x 5 - x 3) * 4
        linarith only [h1,h2,h3,h4]
      · change x 3 = x 4 + (x 5 - x 3) * 7
        linarith only [h1,h2,h3,h4]
      · change x 4 = x 4 + (x 5 - x 3) * 0
        linarith only [h1,h2,h3,h4]
      · change x 5 = x 4 + (x 5 - x 3) * 8
        linarith only [h1,h2,h3,h4]
  -- midpoint labels: 1, 3, 5, 4
  · refine shape_of_surj x (x 2) (x 5 - x 1) ![5,2,0,4,1,3] ?_ ?_ ?_
    · exact sub_ne_zero.mpr (fun h => (by decide : (5 : Fin 6) ≠ 1) (hinj h))
    · intro j
      fin_cases j
      · exact ⟨2, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨5, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨0, rfl⟩
    · intro t
      fin_cases t
      · change x 0 = x 2 + (x 5 - x 1) * 14
        linarith only [h1,h2,h3,h4]
      · change x 1 = x 2 + (x 5 - x 1) * 7
        linarith only [h1,h2,h3,h4]
      · change x 2 = x 2 + (x 5 - x 1) * 0
        linarith only [h1,h2,h3,h4]
      · change x 3 = x 2 + (x 5 - x 1) * 9
        linarith only [h1,h2,h3,h4]
      · change x 4 = x 2 + (x 5 - x 1) * 4
        linarith only [h1,h2,h3,h4]
      · change x 5 = x 2 + (x 5 - x 1) * 8
        linarith only [h1,h2,h3,h4]
  -- midpoint labels: 1, 3, 1, 5
  · exfalso
    exact (by decide : (1 : Fin 6) ≠ 4)
      (hinj (by linarith only [h1,h2,h3,h4]))
  -- midpoint labels: 1, 3, 1, 2
  · exfalso
    exact (by decide : (0 : Fin 6) ≠ 5)
      (hinj (by linarith only [h1,h2,h3,h4]))
  -- midpoint labels: 1, 3, 1, 4
  · exfalso
    exact hweak 0 2 3 5 (by decide) (by decide) (by decide)
      (by linarith only [h1,h2,h3,h4])
  -- midpoint labels: 1, 3, 3, 5
  · exfalso
    exact (by decide : (2 : Fin 6) ≠ 3)
      (hinj (by linarith only [h1,h2,h3,h4]))
  -- midpoint labels: 1, 3, 3, 2
  · exfalso
    exact hweak 0 4 1 5 (by decide) (by decide) (by decide)
      (by linarith only [h1,h2,h3,h4])
  -- midpoint labels: 1, 3, 3, 4
  · exfalso
    exact (by decide : (0 : Fin 6) ≠ 5)
      (hinj (by linarith only [h1,h2,h3,h4]))
  -- midpoint labels: 1, 4, 5, 5
  · exfalso
    exact (by decide : (1 : Fin 6) ≠ 4)
      (hinj (by linarith only [h1,h2,h3,h4]))
  -- midpoint labels: 1, 4, 5, 2
  · refine shape_of_surj x (x 0) (x 2 - x 4) ![0,1,3,5,2,4] ?_ ?_ ?_
    · exact sub_ne_zero.mpr (fun h => (by decide : (2 : Fin 6) ≠ 4) (hinj h))
    · intro j
      fin_cases j
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨5, rfl⟩
      · exact ⟨3, rfl⟩
    · intro t
      fin_cases t
      · change x 0 = x 0 + (x 2 - x 4) * 0
        linarith only [h1,h2,h3,h4]
      · change x 1 = x 0 + (x 2 - x 4) * 4
        linarith only [h1,h2,h3,h4]
      · change x 2 = x 0 + (x 2 - x 4) * 8
        linarith only [h1,h2,h3,h4]
      · change x 3 = x 0 + (x 2 - x 4) * 14
        linarith only [h1,h2,h3,h4]
      · change x 4 = x 0 + (x 2 - x 4) * 7
        linarith only [h1,h2,h3,h4]
      · change x 5 = x 0 + (x 2 - x 4) * 9
        linarith only [h1,h2,h3,h4]
  -- midpoint labels: 1, 4, 5, 4
  · exfalso
    exact hweak 0 3 2 5 (by decide) (by decide) (by decide)
      (by linarith only [h1,h2,h3,h4])
  -- midpoint labels: 1, 4, 1, 5
  · exfalso
    exact hweak 0 2 3 5 (by decide) (by decide) (by decide)
      (by linarith only [h1,h2,h3,h4])
  -- midpoint labels: 1, 4, 1, 2
  · exfalso
    exact hweak 0 2 3 5 (by decide) (by decide) (by decide)
      (by linarith only [h1,h2,h3,h4])
  -- midpoint labels: 1, 4, 1, 4
  · exfalso
    exact (by decide : (0 : Fin 6) ≠ 5)
      (hinj (by linarith only [h1,h2,h3,h4]))
  -- midpoint labels: 1, 4, 3, 5
  · refine shape_of_surj x (x 0) (x 3 - x 1) ![0,2,5,3,1,4] ?_ ?_ ?_
    · exact sub_ne_zero.mpr (fun h => (by decide : (3 : Fin 6) ≠ 1) (hinj h))
    · intro j
      fin_cases j
      · exact ⟨0, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨5, rfl⟩
      · exact ⟨2, rfl⟩
    · intro t
      fin_cases t
      · change x 0 = x 0 + (x 3 - x 1) * 0
        linarith only [h1,h2,h3,h4]
      · change x 1 = x 0 + (x 3 - x 1) * 7
        linarith only [h1,h2,h3,h4]
      · change x 2 = x 0 + (x 3 - x 1) * 14
        linarith only [h1,h2,h3,h4]
      · change x 3 = x 0 + (x 3 - x 1) * 8
        linarith only [h1,h2,h3,h4]
      · change x 4 = x 0 + (x 3 - x 1) * 4
        linarith only [h1,h2,h3,h4]
      · change x 5 = x 0 + (x 3 - x 1) * 9
        linarith only [h1,h2,h3,h4]
  -- midpoint labels: 1, 4, 3, 2
  · exfalso
    exact (by decide : (1 : Fin 6) ≠ 4)
      (hinj (by linarith only [h1,h2,h3,h4]))
  -- midpoint labels: 1, 4, 3, 4
  · exfalso
    exact hweak 0 1 2 3 (by decide) (by decide) (by decide)
      (by linarith only [h1,h2,h3,h4])
  -- midpoint labels: 2, 0, 5, 5
  · exfalso
    exact hweak 0 4 2 3 (by decide) (by decide) (by decide)
      (by linarith only [h1,h2,h3,h4])
  -- midpoint labels: 2, 0, 5, 2
  · exfalso
    exact (by decide : (0 : Fin 6) ≠ 5)
      (hinj (by linarith only [h1,h2,h3,h4]))
  -- midpoint labels: 2, 0, 5, 4
  · refine shape_of_surj x (x 3) (x 4 - x 5) ![1,5,4,0,3,2] ?_ ?_ ?_
    · exact sub_ne_zero.mpr (fun h => (by decide : (4 : Fin 6) ≠ 5) (hinj h))
    · intro j
      fin_cases j
      · exact ⟨3, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨5, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨1, rfl⟩
    · intro t
      fin_cases t
      · change x 0 = x 3 + (x 4 - x 5) * 4
        linarith only [h1,h2,h3,h4]
      · change x 1 = x 3 + (x 4 - x 5) * 14
        linarith only [h1,h2,h3,h4]
      · change x 2 = x 3 + (x 4 - x 5) * 9
        linarith only [h1,h2,h3,h4]
      · change x 3 = x 3 + (x 4 - x 5) * 0
        linarith only [h1,h2,h3,h4]
      · change x 4 = x 3 + (x 4 - x 5) * 8
        linarith only [h1,h2,h3,h4]
      · change x 5 = x 3 + (x 4 - x 5) * 7
        linarith only [h1,h2,h3,h4]
  -- midpoint labels: 2, 0, 1, 5
  · refine shape_of_surj x (x 4) (x 2 - x 0) ![2,4,3,5,0,1] ?_ ?_ ?_
    · exact sub_ne_zero.mpr (fun h => (by decide : (2 : Fin 6) ≠ 0) (hinj h))
    · intro j
      fin_cases j
      · exact ⟨4, rfl⟩
      · exact ⟨5, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨3, rfl⟩
    · intro t
      fin_cases t
      · change x 0 = x 4 + (x 2 - x 0) * 7
        linarith only [h1,h2,h3,h4]
      · change x 1 = x 4 + (x 2 - x 0) * 9
        linarith only [h1,h2,h3,h4]
      · change x 2 = x 4 + (x 2 - x 0) * 8
        linarith only [h1,h2,h3,h4]
      · change x 3 = x 4 + (x 2 - x 0) * 14
        linarith only [h1,h2,h3,h4]
      · change x 4 = x 4 + (x 2 - x 0) * 0
        linarith only [h1,h2,h3,h4]
      · change x 5 = x 4 + (x 2 - x 0) * 4
        linarith only [h1,h2,h3,h4]
  -- midpoint labels: 2, 0, 1, 2
  · exfalso
    exact (by decide : (2 : Fin 6) ≠ 3)
      (hinj (by linarith only [h1,h2,h3,h4]))
  -- midpoint labels: 2, 0, 1, 4
  · refine shape_of_surj x (x 5) (x 2 - x 1) ![4,2,3,5,1,0] ?_ ?_ ?_
    · exact sub_ne_zero.mpr (fun h => (by decide : (2 : Fin 6) ≠ 1) (hinj h))
    · intro j
      fin_cases j
      · exact ⟨5, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨3, rfl⟩
    · intro t
      fin_cases t
      · change x 0 = x 5 + (x 2 - x 1) * 9
        linarith only [h1,h2,h3,h4]
      · change x 1 = x 5 + (x 2 - x 1) * 7
        linarith only [h1,h2,h3,h4]
      · change x 2 = x 5 + (x 2 - x 1) * 8
        linarith only [h1,h2,h3,h4]
      · change x 3 = x 5 + (x 2 - x 1) * 14
        linarith only [h1,h2,h3,h4]
      · change x 4 = x 5 + (x 2 - x 1) * 4
        linarith only [h1,h2,h3,h4]
      · change x 5 = x 5 + (x 2 - x 1) * 0
        linarith only [h1,h2,h3,h4]
  -- midpoint labels: 2, 0, 3, 5
  · exfalso
    exact (by decide : (0 : Fin 6) ≠ 5)
      (hinj (by linarith only [h1,h2,h3,h4]))
  -- midpoint labels: 2, 0, 3, 2
  · exfalso
    exact hweak 0 1 4 5 (by decide) (by decide) (by decide)
      (by linarith only [h1,h2,h3,h4])
  -- midpoint labels: 2, 0, 3, 4
  · refine shape_of_surj x (x 1) (x 0 - x 3) ![3,0,1,2,4,5] ?_ ?_ ?_
    · exact sub_ne_zero.mpr (fun h => (by decide : (0 : Fin 6) ≠ 3) (hinj h))
    · intro j
      fin_cases j
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨5, rfl⟩
    · intro t
      fin_cases t
      · change x 0 = x 1 + (x 0 - x 3) * 8
        linarith only [h1,h2,h3,h4]
      · change x 1 = x 1 + (x 0 - x 3) * 0
        linarith only [h1,h2,h3,h4]
      · change x 2 = x 1 + (x 0 - x 3) * 4
        linarith only [h1,h2,h3,h4]
      · change x 3 = x 1 + (x 0 - x 3) * 7
        linarith only [h1,h2,h3,h4]
      · change x 4 = x 1 + (x 0 - x 3) * 9
        linarith only [h1,h2,h3,h4]
      · change x 5 = x 1 + (x 0 - x 3) * 14
        linarith only [h1,h2,h3,h4]
  -- midpoint labels: 2, 3, 5, 5
  · exfalso
    exact (by decide : (1 : Fin 6) ≠ 4)
      (hinj (by linarith only [h1,h2,h3,h4]))
  -- midpoint labels: 2, 3, 5, 2
  · exfalso
    exact hweak 0 1 4 5 (by decide) (by decide) (by decide)
      (by linarith only [h1,h2,h3,h4])
  -- midpoint labels: 2, 3, 5, 4
  · refine shape_of_surj x (x 0) (x 4 - x 2) ![0,5,2,1,3,4] ?_ ?_ ?_
    · exact sub_ne_zero.mpr (fun h => (by decide : (4 : Fin 6) ≠ 2) (hinj h))
    · intro j
      fin_cases j
      · exact ⟨0, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨5, rfl⟩
      · exact ⟨1, rfl⟩
    · intro t
      fin_cases t
      · change x 0 = x 0 + (x 4 - x 2) * 0
        linarith only [h1,h2,h3,h4]
      · change x 1 = x 0 + (x 4 - x 2) * 14
        linarith only [h1,h2,h3,h4]
      · change x 2 = x 0 + (x 4 - x 2) * 7
        linarith only [h1,h2,h3,h4]
      · change x 3 = x 0 + (x 4 - x 2) * 4
        linarith only [h1,h2,h3,h4]
      · change x 4 = x 0 + (x 4 - x 2) * 8
        linarith only [h1,h2,h3,h4]
      · change x 5 = x 0 + (x 4 - x 2) * 9
        linarith only [h1,h2,h3,h4]
  -- midpoint labels: 2, 3, 1, 5
  · refine shape_of_surj x (x 0) (x 1 - x 3) ![0,3,1,2,5,4] ?_ ?_ ?_
    · exact sub_ne_zero.mpr (fun h => (by decide : (1 : Fin 6) ≠ 3) (hinj h))
    · intro j
      fin_cases j
      · exact ⟨0, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨5, rfl⟩
      · exact ⟨4, rfl⟩
    · intro t
      fin_cases t
      · change x 0 = x 0 + (x 1 - x 3) * 0
        linarith only [h1,h2,h3,h4]
      · change x 1 = x 0 + (x 1 - x 3) * 8
        linarith only [h1,h2,h3,h4]
      · change x 2 = x 0 + (x 1 - x 3) * 4
        linarith only [h1,h2,h3,h4]
      · change x 3 = x 0 + (x 1 - x 3) * 7
        linarith only [h1,h2,h3,h4]
      · change x 4 = x 0 + (x 1 - x 3) * 14
        linarith only [h1,h2,h3,h4]
      · change x 5 = x 0 + (x 1 - x 3) * 9
        linarith only [h1,h2,h3,h4]
  -- midpoint labels: 2, 3, 1, 2
  · exfalso
    exact hweak 0 1 4 5 (by decide) (by decide) (by decide)
      (by linarith only [h1,h2,h3,h4])
  -- midpoint labels: 2, 3, 1, 4
  · exfalso
    exact (by decide : (1 : Fin 6) ≠ 4)
      (hinj (by linarith only [h1,h2,h3,h4]))
  -- midpoint labels: 2, 3, 3, 5
  · exfalso
    exact hweak 0 4 1 5 (by decide) (by decide) (by decide)
      (by linarith only [h1,h2,h3,h4])
  -- midpoint labels: 2, 3, 3, 2
  · exfalso
    exact (by decide : (0 : Fin 6) ≠ 5)
      (hinj (by linarith only [h1,h2,h3,h4]))
  -- midpoint labels: 2, 3, 3, 4
  · exfalso
    exact hweak 0 2 1 4 (by decide) (by decide) (by decide)
      (by linarith only [h1,h2,h3,h4])
  -- midpoint labels: 2, 4, 5, 5
  · exfalso
    exact (by decide : (0 : Fin 6) ≠ 5)
      (hinj (by linarith only [h1,h2,h3,h4]))
  -- midpoint labels: 2, 4, 5, 2
  · exfalso
    exact (by decide : (2 : Fin 6) ≠ 3)
      (hinj (by linarith only [h1,h2,h3,h4]))
  -- midpoint labels: 2, 4, 5, 4
  · exfalso
    exact (by decide : (1 : Fin 6) ≠ 4)
      (hinj (by linarith only [h1,h2,h3,h4]))
  -- midpoint labels: 2, 4, 1, 5
  · refine shape_of_surj x (x 3) (x 5 - x 4) ![5,1,4,0,2,3] ?_ ?_ ?_
    · exact sub_ne_zero.mpr (fun h => (by decide : (5 : Fin 6) ≠ 4) (hinj h))
    · intro j
      fin_cases j
      · exact ⟨3, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨5, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨0, rfl⟩
    · intro t
      fin_cases t
      · change x 0 = x 3 + (x 5 - x 4) * 14
        linarith only [h1,h2,h3,h4]
      · change x 1 = x 3 + (x 5 - x 4) * 4
        linarith only [h1,h2,h3,h4]
      · change x 2 = x 3 + (x 5 - x 4) * 9
        linarith only [h1,h2,h3,h4]
      · change x 3 = x 3 + (x 5 - x 4) * 0
        linarith only [h1,h2,h3,h4]
      · change x 4 = x 3 + (x 5 - x 4) * 7
        linarith only [h1,h2,h3,h4]
      · change x 5 = x 3 + (x 5 - x 4) * 8
        linarith only [h1,h2,h3,h4]
  -- midpoint labels: 2, 4, 1, 2
  · exfalso
    exact (by decide : (0 : Fin 6) ≠ 5)
      (hinj (by linarith only [h1,h2,h3,h4]))
  -- midpoint labels: 2, 4, 1, 4
  · exfalso
    exact hweak 0 3 2 5 (by decide) (by decide) (by decide)
      (by linarith only [h1,h2,h3,h4])
  -- midpoint labels: 2, 4, 3, 5
  · refine shape_of_surj x (x 1) (x 5 - x 2) ![5,0,2,1,4,3] ?_ ?_ ?_
    · exact sub_ne_zero.mpr (fun h => (by decide : (5 : Fin 6) ≠ 2) (hinj h))
    · intro j
      fin_cases j
      · exact ⟨1, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨5, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨0, rfl⟩
    · intro t
      fin_cases t
      · change x 0 = x 1 + (x 5 - x 2) * 14
        linarith only [h1,h2,h3,h4]
      · change x 1 = x 1 + (x 5 - x 2) * 0
        linarith only [h1,h2,h3,h4]
      · change x 2 = x 1 + (x 5 - x 2) * 7
        linarith only [h1,h2,h3,h4]
      · change x 3 = x 1 + (x 5 - x 2) * 4
        linarith only [h1,h2,h3,h4]
      · change x 4 = x 1 + (x 5 - x 2) * 9
        linarith only [h1,h2,h3,h4]
      · change x 5 = x 1 + (x 5 - x 2) * 8
        linarith only [h1,h2,h3,h4]
  -- midpoint labels: 2, 4, 3, 2
  · exfalso
    exact hweak 0 1 4 5 (by decide) (by decide) (by decide)
      (by linarith only [h1,h2,h3,h4])
  -- midpoint labels: 2, 4, 3, 4
  · exfalso
    exact (by decide : (0 : Fin 6) ≠ 5)
      (hinj (by linarith only [h1,h2,h3,h4]))

/-- One actual integer realization of all four triples. -/
def witnessNat : Fin 6 → ℕ := ![7,0,14,8,9,4]

def witness (i : Fin 6) : ℝ := (witnessNat i : ℝ)

private theorem witnessNat_injective : ∀ i j : Fin 6,
    witnessNat i = witnessNat j → i = j := by decide

private theorem witnessNat_weak : ∀ i j k l : Fin 6,
    i < j → k < l → (i,j) ≠ (k,l) →
    witnessNat i + witnessNat j ≠ witnessNat k + witnessNat l := by decide

theorem witness_realizes_pasch : Function.Injective witness ∧ WeakSix witness ∧ Pasch witness := by
  refine ⟨?_,?_,?_⟩
  · intro i j h
    apply witnessNat_injective i j
    change (witnessNat i : ℝ) = (witnessNat j : ℝ) at h
    exact_mod_cast h
  · intro i j k l hij hkl hp h
    apply witnessNat_weak i j k l hij hkl hp
    change (witnessNat i : ℝ) + (witnessNat j : ℝ) =
      (witnessNat k : ℝ) + (witnessNat l : ℝ) at h
    exact_mod_cast h
  · refine ⟨Or.inl ?_, Or.inr (Or.inl ?_), Or.inl ?_, Or.inr (Or.inr ?_)⟩
    · change 2 * (witnessNat 0 : ℝ) = (witnessNat 1 : ℝ) + witnessNat 2
      exact_mod_cast (by decide : 2 * witnessNat 0 = witnessNat 1 + witnessNat 2)
    · change 2 * (witnessNat 3 : ℝ) = (witnessNat 0 : ℝ) + witnessNat 4
      exact_mod_cast (by decide : 2 * witnessNat 3 = witnessNat 0 + witnessNat 4)
    · change 2 * (witnessNat 5 : ℝ) = (witnessNat 1 : ℝ) + witnessNat 3
      exact_mod_cast (by decide : 2 * witnessNat 5 = witnessNat 1 + witnessNat 3)
    · change 2 * (witnessNat 4 : ℝ) = (witnessNat 5 : ℝ) + witnessNat 2
      exact_mod_cast (by decide : 2 * witnessNat 4 = witnessNat 5 + witnessNat 2)

#print axioms pasch_affine_rigidity
#print axioms witness_realizes_pasch

end Erdos757.PaschRigidity
