import Erdos865.Recurrence

namespace Erdos865

/-- Removing the +1 in the degree numerator fails already at one hole. -/
theorem degree_rounding_boundary :
    BadDegree {1, 2} {3} 1 = 1 ∧ BadDegree {1, 2} {3} 2 = 1 := by
  decide

/-- At equality in the extension budget the single hole 8 blocks all candidates. -/
theorem strict_budget_blocks_all_extensions :
    ∀ c ∈ Finset.Icc 6 8,
      ¬ (c ∈ ({1, 2, 3, 6, 7, 9, 10} : Finset ℕ) ∧
         c + 1 ∈ ({1, 2, 3, 6, 7, 9, 10} : Finset ℕ) ∧
         c + 2 ∈ ({1, 2, 3, 6, 7, 9, 10} : Finset ℕ)) := by
  decide

end Erdos865
