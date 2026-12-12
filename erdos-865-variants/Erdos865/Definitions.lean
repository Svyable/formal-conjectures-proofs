import Erdos865.GraphCapacity
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat

namespace Erdos865

/-- Vertices are in A, and every sum of distinct vertices is in A. -/
def PairSumFree (A : Finset ℕ) (k : ℕ) : Prop :=
  ∀ S : Finset ℕ, S ⊆ A → S.card = k →
    ¬ RelationClique (fun a b => a + b ∈ A) S

/-- Finite extremal function, defined independently of any upper bound. -/
noncomputable def extremal (k N : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 N).powerset.filter (fun A => PairSumFree A k)).sup Finset.card

theorem card_le_extremal (A : Finset ℕ) (k N : ℕ)
    (hA : A ⊆ Finset.Icc 1 N) (hfree : PairSumFree A k) :
    A.card ≤ extremal k N := by
  classical
  exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA, hfree⟩)

theorem pairSumFree_mono {A B : Finset ℕ} {k : ℕ}
    (hA : PairSumFree A k) (hBA : B ⊆ A) : PairSumFree B k := by
  intro S hSB hS hclique
  apply hA S (hSB.trans hBA) hS
  intro a ha b hb hab
  exact hBA (hclique a ha b hb hab)

end Erdos865
