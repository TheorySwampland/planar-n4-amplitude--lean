import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.FlowPath
import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.Moment
import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.Bound
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Identification on a fixed-root-ratio trajectory

Equation (5) of the direct proof. The derivative in (3) determines the weighted
integral up to a constant on each trajectory. Its decay at the forward endpoint
determines that constant, even when two coordinates coincide.
-/

noncomputable section

namespace ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop

open Real Filter
open scoped Topology

variable {u v w : ℝ}

namespace Trajectory

variable (p : Trajectory u v w)

/-- The logarithmic growth of the kernel is killed by the square-root factor. -/
private theorem sqrt_log_limit :
    Tendsto (fun x => √(p.U x) + |log (p.U x)| * √(p.U x)) atTop (𝓝 0) := by
  have hu : Tendsto p.U atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨p.limU, Eventually.of_forall p.posU⟩
  have hlog := (tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : 0 < (1/2 : ℝ))).comp hu
  have ht : Tendsto (fun x => |log (p.U x)| * √(p.U x)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ← sqrt_eq_rpow, abs_mul, abs_of_nonneg (sqrt_nonneg _),
      abs_zero] using hlog.abs
  simpa only [sqrt_zero, zero_add] using p.limU.sqrt.add ht

theorem weighted_phi_limit (h : Reg u v w) :
    Tendsto (fun x => 2 * rho (p.U x) (p.V x) (p.W x) * phi (p.U x) (p.V x) (p.W x))
      atTop (𝓝 0) := by
  obtain ⟨K, _, hK⟩ := phi_bound
  have hg := (p.sqrt_log_limit.mul p.limW.sqrt).const_mul (2*K)
  rw [zero_mul, mul_zero] at hg
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hg
  filter_upwards [p.limU.eventually_lt_const (by norm_num : (0 : ℝ) < 1/2),
    p.limW.eventually_const_lt (by norm_num : (1 : ℝ)/2 < 1)] with x hu hw
  have hr := p.reg h x
  have hp := mul_pos (by norm_num : 0 < (2 : ℝ)) (p.rho_pos x)
  rw [Function.comp_apply, abs_mul, abs_of_pos hp]
  refine (mul_le_mul_of_nonneg_left
    (hK _ _ _ hr.u_pos hu.le hr.v_pos hr.v_lt hw.le hr.w_lt) hp.le).trans_eq ?_
  rw [rho, sqrt_mul (mul_pos hr.u_pos hr.v_pos).le, sqrt_mul hr.u_pos.le]
  have hv := (sqrt_pos.mpr hr.v_pos).ne'
  field_simp

/-- Cancel the logarithmic flux against the two moving moment derivatives. -/
private theorem velocity (h : Reg u v w) :
    2 * rho u v w * (slopeL u * log (v/w)) +
      mu v w u ^ 2 / (chi u v w + cosh (mu v w u)) * (-(1 - w)) +
      mu w u v ^ 2 / (chi u v w + cosh (mu w u v)) * (1 - v) = 0 := by
  have hv := h.cycle.cosh_mu
  have hw := h.cycle.cycle.cosh_mu
  rw [chi_cycle u v w, rho_cycle u v w] at hv
  rw [chi_cycle v w u, chi_cycle u v w, rho_cycle v w u, rho_cycle u v w] at hw
  have hs : slopeL u = (mu v w u + mu w u v) / (1 - u) := by
    rw [h.mu_add, slopeL, dslope_of_ne _ h.u_lt.ne, slope_def_field, log_one, sub_zero,
      ← neg_div_neg_eq, neg_sub]
  rw [hv, hw, hs, ← h.mu_sub]
  have hr := h.rho_pos
  have hu1 := (sub_pos.mpr h.u_lt).ne'
  have hv1 := (sub_pos.mpr h.v_lt).ne'
  have hw1 := (sub_pos.mpr h.w_lt).ne'
  field_simp
  ring

/-- The conserved combination omits the first moment because `mu u v w` is constant. -/
private def total (x : ℝ) : ℝ :=
  2 * rho (p.U x) (p.V x) (p.W x) * phi (p.U x) (p.V x) (p.W x) +
    moment (mu (p.V x) (p.W x) (p.U x)) (chi u v w) +
    moment (mu (p.W x) (p.U x) (p.V x)) (chi u v w)

private theorem dTotal (h : Reg u v w) (x : ℝ)
    (hφ : HasDerivAt (fun y => phi (p.U y) (p.V y) (p.W y))
      (slopeL (p.U x) * log (p.V x / p.W x) -
        (p.V x - p.W x) * phi (p.U x) (p.V x) (p.W x)) x) :
    HasDerivAt p.total 0 x := by
  have hv := (moment_hasDerivAt h.chi_gt _).comp x (p.dMuV h x)
  have hw := (moment_hasDerivAt h.chi_gt _).comp x (p.dMuW h x)
  have hmain := ((p.dRho x).const_mul 2).fun_mul hφ
  convert! (hmain.fun_add hv).fun_add hw using 1
  rw [← p.chi_eq x]
  exact (velocity (p.reg h x)).symm.trans (by ring)

private theorem total_limit (h : Reg u v w) :
    Tendsto p.total atTop
      (𝓝 (0 + (-moment (mu u v w) (chi u v w)) + fullMoment (chi u v w))) := by
  have hv := (moment_hasDerivAt h.chi_gt _).continuousAt.tendsto.comp (p.limMuV h)
  have hw := (moment_tendsto h.chi_gt).comp (p.limMuW h)
  rw [← moment_neg h.chi_gt]
  exact ((p.weighted_phi_limit h).add hv).add hw

end Trajectory

/-- Integrate (3) along a trajectory through each point and take its forward limit. -/
theorem phi_identification_of_flow
    (hder : ∀ {U V W : ℝ → ℝ} {x : ℝ}, Reg (U x) (V x) (W x) →
      HasDerivAt U (U x * (V x - W x)) x →
      HasDerivAt V (-(V x) * (1 - V x)) x →
      HasDerivAt W (W x * (1 - W x)) x →
      HasDerivAt (fun y => phi (U y) (V y) (W y))
        (slopeL (U x) * Real.log (V x / W x) - (V x - W x) * phi (U x) (V x) (W x)) x)
    {u v w : ℝ} (h : Reg u v w) :
    2 * rho u v w * phi u v w =
      fullMoment (chi u v w) - moment (mu u v w) (chi u v w) -
        moment (mu v w u) (chi u v w) - moment (mu w u v) (chi u v w) := by
  obtain ⟨p⟩ := Trajectory.exists_of_pos h.u_pos ⟨h.v_pos, h.v_lt⟩ ⟨h.w_pos, h.w_lt⟩
  have hd : ∀ x, HasDerivAt p.total 0 x := fun x =>
    p.dTotal h x (hder (p.reg h x) (p.dU x) (p.dV x) (p.dW x))
  have hc : ∀ x, p.total 0 = p.total x :=
    is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) 0
  have hl : Tendsto p.total atTop (𝓝 (p.total 0)) :=
    tendsto_const_nhds.congr' (Eventually.of_forall hc)
  have he := tendsto_nhds_unique hl (p.total_limit h)
  simp only [Trajectory.total, p.hu, p.hv, p.hw] at he
  linarith only [he]

end ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop
