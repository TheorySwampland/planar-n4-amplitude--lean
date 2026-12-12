import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.MassBasic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Smoothness of a single summand on the selected branch

Every argument of a polylogarithm inside the paired terms, including each
reciprocal, is strictly negative. The remaining term involves a coordinate
strictly between zero and one.
-/

noncomputable section

namespace ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop

open Real
open scoped ContDiff

/-- One coordinate's contribution in equation (1), where `t = arcosh (chi u v w)`. -/
def rootTerm (x m t : ℝ) : ℝ :=
  mass m t - polylog 4 (1 - x⁻¹) / 2 + Real.pi ^ 2 / 12 * yTerm x

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E}
  {x y m t : E → ℝ}

private theorem comp_polylog_neg (n : ℕ)
    (hx : ContDiffAt ℝ ∞ x p) (hx0 : x p < 0) :
    ContDiffAt ℝ ∞ (fun q => polylog n (x q)) p :=
  (polylog_contDiffAt n (hx0.trans zero_lt_one) hx0.ne).comp p hx

private theorem comp_ell_neg (n : ℕ)
    (hx : ContDiffAt ℝ ∞ x p) (hx0 : x p < 0) :
    ContDiffAt ℝ ∞ (fun q => ell n (x q)) p := by
  have hi : ContDiffAt ℝ ∞ (fun q => (x q)⁻¹) p := hx.inv hx0.ne
  have hn : (x p)⁻¹ < 0 := inv_lt_zero.mpr hx0
  exact ((comp_polylog_neg n hx hx0).sub
    (contDiffAt_const.mul (comp_polylog_neg n hi hn))).div_const 2

private theorem comp_lFour_neg (hx : ContDiffAt ℝ ∞ x p) (hy : ContDiffAt ℝ ∞ y p)
    (hx0 : x p < 0) (hy0 : y p < 0) :
    ContDiffAt ℝ ∞ (fun q => lFour (x q) (y q)) p := by
  have hr := (hx.mul hy).log (mul_ne_zero hx0.ne hy0.ne)
  have hp := fun n => (comp_ell_neg n hx hx0).add (comp_ell_neg n hy hy0)
  exact (((((hr.pow 4).div_const 384).add (hp 4)).sub
    ((hr.div_const 2).mul (hp 3))).add
    (((hr.pow 2).div_const 8).mul (hp 2))).sub
    (((hr.pow 3).div_const 48).mul (hp 1))

theorem contDiffAt_mass (hm : ContDiffAt ℝ ∞ m p) (ht : ContDiffAt ℝ ∞ t p) :
    ContDiffAt ℝ ∞ (fun q => mass (m q) (t q)) p :=
  comp_lFour_neg (hm.sub ht).exp.neg (hm.add ht).exp.neg
    (neg_lt_zero.mpr (exp_pos _)) (neg_lt_zero.mpr (exp_pos _))

theorem contDiffAt_rootTerm (hx : ContDiffAt ℝ ∞ x p)
    (hm : ContDiffAt ℝ ∞ m p) (ht : ContDiffAt ℝ ∞ t p)
    (hx0 : 0 < x p) (hx1 : x p < 1) :
    ContDiffAt ℝ ∞ (fun q => rootTerm (x q) (m q) (t q)) p := by
  have harg : 1 - (x p)⁻¹ < 0 := sub_neg.mpr ((one_lt_inv₀ hx0).mpr hx1)
  have hli := comp_polylog_neg 4 (contDiffAt_const.sub (hx.inv hx0.ne')) harg
  exact ((contDiffAt_mass hm ht).sub (hli.div_const 2)).add
    (contDiffAt_const.mul ((yTerm_contDiffAt hx0 hx1).comp p hx))

end Smooth

end ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop
