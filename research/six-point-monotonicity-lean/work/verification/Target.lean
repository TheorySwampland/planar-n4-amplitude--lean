import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.OneLoop.Solution
import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.Solution

/-! This file imports only the two solutions. It has no challenge module. -/

open ResearchAtlas.Atlas0038SixPointCompleteMonotonicity
open scoped ContDiff

#check OneLoop.one_loop_complete_monotonicity
#check TwoLoop.two_loop_complete_monotonicity
#print axioms OneLoop.one_loop_complete_monotonicity
#print axioms TwoLoop.two_loop_complete_monotonicity
#check TwoLoop.coefficient_gt
#check TwoLoop.strict_mixed
#print axioms TwoLoop.coefficient_gt
#print axioms TwoLoop.strict_mixed

example : IsCompletelyMonotoneAtLoop 1 OneLoop.coefficient :=
  OneLoop.one_loop_complete_monotonicity

example : IsCompletelyMonotoneAtLoop 2 TwoLoop.coefficient :=
  TwoLoop.two_loop_complete_monotonicity

example :
    ContDiffOn ℝ ∞ TwoLoop.coefficient positiveRegion ∧
    ∀ (i j k : ℕ) (p : ℝ × ℝ × ℝ), p ∈ positiveRegion →
      0 ≤ (-1 : ℝ) ^ (2 + i + j + k) * mixedPartial i j k TwoLoop.coefficient p :=
  TwoLoop.two_loop_complete_monotonicity
