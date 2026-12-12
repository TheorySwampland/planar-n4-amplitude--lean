import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.Basic

/-!
# One GSVV summand on the negative real branch

The coordinate `m` is the logarithm of a cross ratio divided by the square root
of their product. The two arguments of `lFour` have logarithmic magnitudes
`m - t` and `m + t`. All polylogarithms in this file use the Atlas definition
by oriented integration, even when the magnitude is greater than one.
-/

noncomputable section

namespace ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop

open Real

/-- The contribution denoted by M in §1 of the direct proof, with C = cosh t. -/
def mass (m t : ℝ) : ℝ := lFour (-exp (m - t)) (-exp (m + t))

/-- The elementary logarithm B, again parametrized by t instead of C. -/
def blog (m t : ℝ) : ℝ := log (1 + 2 * cosh t * exp m + exp (2 * m))

theorem ell_one_neg_exp (b : ℝ) :
    ell 1 (-exp b) = b / 2 - log (1 + exp b) := by
  have h : 1 + (exp b)⁻¹ = (1 + exp b) / exp b := by
    field_simp
    ring
  simp only [ell, polylog, inv_neg, sub_neg_eq_add, pow_one, h,
    log_div (show 1 + exp b ≠ 0 by positivity) (exp_pos b).ne', log_exp]
  ring

end ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop
