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

-- Real branch, normalization, value and smoothness.
#print axioms polylog_hasDerivAt
#print axioms TwoLoop.polylog_hasDerivAt_zero
#print axioms TwoLoop.yTerm_hasDerivAt_one
#print axioms TwoLoop.polylog_two_add_div_sub_one
#print axioms TwoLoop.Reg.root_pair
#print axioms TwoLoop.Reg.j_eq
#print axioms TwoLoop.mass_integral
#print axioms TwoLoop.mass_hasDerivAt
#print axioms TwoLoop.coefficient_eq
#print axioms TwoLoop.coefficient_smooth

-- Bounds, parameter derivatives and identification.
#print axioms TwoLoop.major_integrable
#print axioms TwoLoop.phi_bound
#print axioms TwoLoop.jetTerm_integrable
#print axioms TwoLoop.jet_hasDerivAt
#print axioms TwoLoop.extra_hasDerivAt
#print axioms TwoLoop.jet_pos
#print axioms TwoLoop.extra_pos
#print axioms TwoLoop.integral_divergence_box
#print axioms TwoLoop.densityA_divergence
#print axioms TwoLoop.densityB_divergence
#print axioms TwoLoop.fluxA
#print axioms TwoLoop.fluxB
#print axioms TwoLoop.transport
#print axioms TwoLoop.cross_flux
#print axioms TwoLoop.Fermi.first_moment
#print axioms TwoLoop.fullMoment_eq
#print axioms TwoLoop.moment_tendsto
#print axioms TwoLoop.phi_identification_of_flow
#check TwoLoop.phi_identification
#print axioms TwoLoop.phi_identification

-- Gradient, two and three active coordinates, arbitrary orders.
#check TwoLoop.coefficient_gradient
#print axioms TwoLoop.coefficient_gradient
#print axioms TwoLoop.signed_scalarTerm
#check TwoLoop.step_vu
#print axioms TwoLoop.step_vu
#check TwoLoop.step_wvu
#print axioms TwoLoop.step_wvu
#print axioms TwoLoop.steps_perm
#print axioms TwoLoop.steps_axisWord
#print axioms TwoLoop.strict_mixed_of_three

-- Directly reused Mathlib results.
#print axioms Real.cosh_arcosh
#print axioms Real.hasDerivAt_arcosh
#print axioms MeasureTheory.integral_divergence_prod_Icc_of_hasFDerivAt_of_le
#print axioms MeasureTheory.tendsto_integral_filter_of_dominated_convergence
#print axioms hasFDerivAt_integral_of_dominated_of_fderiv_le
#print axioms hasSum_zeta_two
#print axioms ContDiffAt.isSymmSndFDerivAt
