import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.Region
import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.MassBasic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Coordinate identities for the gradient

On the open region the logarithm in a GSVV summand depends only on the
other two cross ratios. This separates its derivative from the coefficient
of the common differential of `chi` in formula (6).
-/

noncomputable section

namespace ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop

open Real Filter
open scoped Topology

variable {u v w : ℝ}

theorem Reg.rho_deriv (h : Reg u v w) :
    HasDerivAt (fun x => rho x v w) (rho u v w / (2*u)) u := by
  have hu := h.u_pos
  have hp := mul_pos (mul_pos hu h.v_pos) h.w_pos
  have hr := h.rho_pos
  refine ((((hasDerivAt_id' u).mul_const v).mul_const w).sqrt hp.ne').congr_deriv ?_
  change (1*v*w) / (2*rho u v w) = _
  field_simp
  nlinarith only [h.rho_sq]

theorem Reg.chi_deriv (h : Reg u v w) :
    HasDerivAt (fun x => chi x v w) (-(1+u-v-w) / (4*u*rho u v w)) u := by
  have hu := h.u_pos
  have hr := h.rho_pos
  have hd := (((hasDerivAt_id' u).const_sub 1).sub_const v).sub_const w
  refine (hd.fun_div (h.rho_deriv.const_mul 2) (by dsimp; positivity)).congr_deriv ?_
  field_simp
  ring

/-- Cubic combination in §4 of the direct proof. -/
theorem Reg.mu_cube (h : Reg u v w) :
    mu v w u ^ 3 + mu w u v ^ 3 = -log u * (log u ^ 2 + 3 * log (v/w) ^ 2) / 4 := by
  have hu : log u = -(mu v w u + mu w u v) := by linarith only [h.mu_add]
  rw [hu, ← h.mu_sub]
  ring

private def logOdds (x : ℝ) := log (1 - x) - log x

private lemma logOdds_deriv (h : Reg u v w) :
    HasDerivAt logOdds (-1 / (u*(1-u))) u := by
  have hu := h.u_pos
  have hu1 := sub_pos.mpr h.u_lt
  have hd := ((hasDerivAt_id' u).const_sub 1).log hu1.ne'
  refine (hd.fun_sub (hasDerivAt_log hu.ne')).congr_deriv ?_
  field_simp
  ring

private lemma blog_eq (h : Reg u v w) :
    blog (mu u v w) (arcosh (chi u v w)) = logOdds v + logOdds w := by
  have hr := h.rho_pos
  have hu := h.u_pos
  have hv := h.v_pos
  have hw := h.w_pos
  have hv' := sub_pos.mpr h.v_lt
  have hw' := sub_pos.mpr h.w_lt
  have hB : 1 + 2 * chi u v w * exp (mu u v w) + exp (2 * mu u v w) =
      2 * exp (mu u v w) * (chi u v w + cosh (mu u v w)) := by
    rw [cosh_eq, exp_neg, two_mul (mu _ _ _), exp_add]
    field_simp
    ring
  rw [blog, cosh_arcosh h.chi_gt.le, hB, h.cosh_mu, mu, exp_log (div_pos hu hr),
    logOdds, logOdds, ← log_div hv'.ne' hv.ne', ← log_div hw'.ne' hw.ne',
    ← log_mul (by positivity) (by positivity)]
  congr 1
  field_simp
  rw [h.rho_sq]

/-- Derivative in the first coordinate of the summand indexed by `u`. -/
theorem Reg.blog_deriv_u (h : Reg u v w) :
    HasDerivAt (fun x => blog (mu x v w) (arcosh (chi x v w))) 0 u := by
  refine (hasDerivAt_const u (logOdds v + logOdds w)).congr_of_eventuallyEq ?_
  filter_upwards [h.eventually_u] with x hx using blog_eq hx

/-- Derivative in the first coordinate of the summand indexed by `v`. -/
theorem Reg.blog_deriv_v (h : Reg u v w) :
    HasDerivAt (fun x => blog (mu v w x) (arcosh (chi x v w))) (-1 / (u*(1-u))) u := by
  refine ((logOdds_deriv h).const_add (logOdds w)).congr_of_eventuallyEq ?_
  filter_upwards [h.eventually_u] with x hx
  rw [← chi_cycle x v w]
  exact blog_eq hx.cycle

/-- Derivative in the first coordinate of the summand indexed by `w`. -/
theorem Reg.blog_deriv_w (h : Reg u v w) :
    HasDerivAt (fun x => blog (mu w x v) (arcosh (chi x v w))) (-1 / (u*(1-u))) u := by
  refine ((logOdds_deriv h).add_const (logOdds v)).congr_of_eventuallyEq ?_
  filter_upwards [h.eventually_u] with x hx
  rw [← chi_cycle x v w, ← chi_cycle v w x]
  exact blog_eq hx.cycle.cycle

end ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop
