import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.Scalar
import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.OneLoop.Solution

namespace ResearchAtlas.Atlas0038SixPointCompleteMonotonicity
#check OneLoop.one_loop_complete_monotonicity
#check TwoLoop.signed_scalarTerm
#check TwoLoop.scalarTerm_contDiffAt
#check TwoLoop.polylog_hasDerivAt_zero
#check TwoLoop.yTerm_hasDerivAt_one
#check TwoLoop.polylog_two_add_div_sub_one
#check TwoLoop.signed_dslope_endpoint
#check TwoLoop.polylog_neg
#print axioms TwoLoop.polylog_hasDerivAt_zero
#print axioms TwoLoop.yTerm_hasDerivAt_one
#print axioms TwoLoop.polylog_two_add_div_sub_one
#print axioms TwoLoop.yTerm_eq_neg_polylog
#print axioms TwoLoop.polylog_neg
#print axioms TwoLoop.signed_dslope_endpoint
#print axioms TwoLoop.signed_scalarTerm
#print axioms TwoLoop.scalarTerm_contDiffAt
#print axioms OneLoop.one_loop_complete_monotonicity
example : IsCompletelyMonotoneAtLoop 1 OneLoop.coefficient :=
  OneLoop.one_loop_complete_monotonicity
end ResearchAtlas.Atlas0038SixPointCompleteMonotonicity
