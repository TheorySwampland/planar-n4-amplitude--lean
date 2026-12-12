import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.GradientCoordinate
import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.Mass
import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.Moment
import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.Root

/-!
# The first derivative of the normalized coefficient

First differentiate the root formula (1) on an open neighborhood, retaining
the endpoint term in (4) and all three finite moments. Then use (5) at the
given point. This order avoids differentiating a pointwise equality.
-/

noncomputable section

namespace ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop

open Real Filter
open scoped Topology

variable {u v w : ℝ}

private lemma polylog_four_deriv (h : Reg u v w) :
    HasDerivAt (fun x : ℝ => polylog 4 (1 - x⁻¹))
      (-polylog 3 (1 - u⁻¹) / (u * (1-u))) u := by
  have hu := h.u_pos
  have hu' := sub_pos.mpr h.u_lt
  have hneg : 1 - u⁻¹ < 0 := sub_neg.mpr ((one_lt_inv₀ hu).mpr h.u_lt)
  have harg := ((hasDerivAt_id' u).fun_inv hu.ne').const_sub 1
  refine ((polylog_hasDerivAt 2 (hneg.trans zero_lt_one) hneg.ne).comp u harg).congr_deriv ?_
  rw [show 1 - u⁻¹ = -(1-u) / u by field_simp; ring]
  field_simp

/-- Differentiate the final polynomial in (1), using (4) to put the result in
the same moment form as the three contributions from `mass`. -/
private lemma endpoint_deriv {t : ℝ → ℝ} {x dt dc : ℝ}
    (hp : 0 < t x) (ht : HasDerivAt t dt x)
    (hc : HasDerivAt (fun y => cosh (t y)) dc x) :
    HasDerivAt (fun y => t y ^ 4 / 24 + π ^ 2 * t y ^ 2 / 12 + π ^ 4 / 72)
      (fullMoment (cosh (t x)) / 2 * dc) x := by
  have hd := ((ht.fun_pow 4).div_const 24).fun_add
    (((ht.fun_pow 2).const_mul (π ^ 2)).div_const 12)
  refine (hd.add_const (π ^ 4 / 72)).congr_deriv ?_
  rw [hc.unique ht.cosh]
  calc
    _ = ((t x ^ 3 + π ^ 2 * t x) / 3) * dt / 2 := by ring
    _ = _ := by rw [← fullMoment_eq hp]; ring

/-- All terms from (1) before invoking the hexagon identification. -/
theorem gradient_moment (h : Reg u v w) :
    HasDerivAt (fun x => coefficient (x,v,w))
      (-scalarTerm u v w / 4 +
        (fullMoment (chi u v w) - moment (mu u v w) (chi u v w) -
          moment (mu v w u) (chi u v w) - moment (mu w u v) (chi u v w)) / 2 *
          (-(1+u-v-w) / (4*u*rho u v w))) u := by
  have hr := h.rho_pos
  have hrv : HasDerivAt (fun x => rho v w x) (rho u v w / (2*u)) u :=
    h.rho_deriv.congr_of_eventuallyEq (Eventually.of_forall fun x => rho_cycle x v w)
  have hrw : HasDerivAt (fun x => rho w x v) (rho u v w / (2*u)) u :=
    hrv.congr_of_eventuallyEq (Eventually.of_forall fun x => rho_cycle v w x)
  have hm₁ := ((hasDerivAt_id' u).fun_div h.rho_deriv hr.ne').log
    (div_pos h.u_pos hr).ne'
  have hm₂ := ((hasDerivAt_const u v).fun_div hrv h.cycle.rho_pos.ne').log
    (div_pos h.v_pos h.cycle.rho_pos).ne'
  have hm₃ := ((hasDerivAt_const u w).fun_div hrw h.cycle.cycle.rho_pos.ne').log
    (div_pos h.w_pos h.cycle.cycle.rho_pos).ne'
  have ht := (hasDerivAt_arcosh h.chi_gt).comp u h.chi_deriv
  have hc : HasDerivAt (fun x => cosh (arcosh (chi x v w))) (-(1+u-v-w) / (4*u*rho u v w)) u := by
    refine h.chi_deriv.congr_of_eventuallyEq ?_
    filter_upwards [h.eventually_u] with x hx using cosh_arcosh hx.chi_gt.le
  have h₁ := mass_hasDerivAt (m := fun x => mu x v w) hm₁ ht h.blog_deriv_u hc
  have h₂ := mass_hasDerivAt (m := fun x => mu v w x) hm₂ ht h.blog_deriv_v hc
  have h₃ := mass_hasDerivAt (m := fun x => mu w x v) hm₃ ht h.blog_deriv_w hc
  have hu := (h₁.fun_sub ((polylog_four_deriv h).div_const 2)).fun_add
    ((yTerm_hasDerivAt h.u_pos h.u_lt).const_mul (π ^ 2 / 12))
  have hv := (h₂.sub_const (polylog 4 (1 - v⁻¹) / 2)).add_const (π ^ 2 / 12 * yTerm v)
  have hw := (h₃.sub_const (polylog 4 (1 - w⁻¹) / 2)).add_const (π ^ 2 / 12 * yTerm w)
  have hend := endpoint_deriv (t := fun x => arcosh (chi x v w)) (arcosh_pos h.chi_gt) ht hc
  have hd := ((hu.fun_add hv).fun_add hw).fun_add hend
  refine (hd.congr_of_eventuallyEq (f₁ := fun x => coefficient (x,v,w)) ?_).congr_deriv ?_
  · filter_upwards [h.eventually_u] with x hx
    rw [coefficient_eq hx]
    simp only [rootTerm, Function.comp_apply, add_assoc]
  · simp only [Function.comp_apply, cosh_arcosh h.chi_gt.le]
    calc
      _ = (mu v w u ^ 3 + mu w u v ^ 3) / 6 * (-1 / (u*(1-u))) +
          polylog 3 (1-u⁻¹) / (u*(1-u)) / 2 + π ^ 2 / 12 * (log u / (u*(1-u))) +
          (fullMoment (chi u v w) - moment (mu u v w) (chi u v w) -
            moment (mu v w u) (chi u v w) - moment (mu w u v) (chi u v w)) / 2 *
            (-(1+u-v-w) / (4*u*rho u v w)) := by ring
      _ = _ := by rw [h.mu_cube, scalarTerm]; ring

/-- Formula (6). Only the value of the identification at this point is used. -/
theorem gradient_of_identification (h : Reg u v w)
    (hid : 2 * rho u v w * phi u v w = fullMoment (chi u v w) -
      moment (mu u v w) (chi u v w) - moment (mu v w u) (chi u v w) -
      moment (mu w u v) (chi u v w)) :
    HasDerivAt (fun x => coefficient (x,v,w))
      (-(scalarTerm u v w + (1 + (1-v-w)/u) * phi u v w) / 4) u := by
  refine (gradient_moment h).congr_deriv ?_
  have hu := h.u_pos
  have hr := h.rho_pos
  rw [← hid]
  field_simp
  ring

end ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop
