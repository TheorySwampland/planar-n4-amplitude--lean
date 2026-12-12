import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.Region
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # The fixed-root-ratio trajectory

Parametrize the two independent coordinates by translated real sigmoids with
opposite velocities. The three coordinates remain positive on the entire line.
The derivatives of the root ratio and of the first logarithmic coordinate then
vanish on the entire line, before imposing any discriminant condition.
-/

noncomputable section

namespace ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop

open Real Filter Set
open scoped Topology

/-- A trajectory through the initial point at time zero, with its forward limits. -/
structure Trajectory (u v w : ℝ) where
  U : ℝ → ℝ
  V : ℝ → ℝ
  W : ℝ → ℝ
  hu : U 0 = u
  hv : V 0 = v
  hw : W 0 = w
  posU : ∀ x, 0 < U x
  posV : ∀ x, 0 < V x
  posW : ∀ x, 0 < W x
  dU : ∀ x, HasDerivAt U (U x * (V x - W x)) x
  dV : ∀ x, HasDerivAt V (-(V x) * (1 - V x)) x
  dW : ∀ x, HasDerivAt W (W x * (1 - W x)) x
  limU : Tendsto U atTop (𝓝 0)
  limV : Tendsto V atTop (𝓝 0)
  limW : Tendsto W atTop (𝓝 1)

namespace Trajectory

variable {u v w : ℝ}

/-- Choose the two translations by surjectivity of the sigmoid onto `(0,1)`. -/
theorem exists_of_pos (hu : 0 < u) (hv : v ∈ Ioo (0 : ℝ) 1) (hw : w ∈ Ioo (0 : ℝ) 1) :
    Nonempty (Trajectory u v w) := by
  obtain ⟨a, ha⟩ := (show v ∈ range sigmoid by rwa [range_sigmoid])
  obtain ⟨b, hb⟩ := (show w ∈ range sigmoid by rwa [range_sigmoid])
  let V : ℝ → ℝ := fun x => sigmoid (a - x)
  let W : ℝ → ℝ := fun x => sigmoid (b + x)
  let q := u / ((1 - v) * (1 - w))
  have hq : 0 < q := div_pos hu (mul_pos (sub_pos.mpr hv.2) (sub_pos.mpr hw.2))
  have dv : ∀ x, HasDerivAt V (-(V x) * (1 - V x)) x := by
    intro x
    have h := (hasDerivAt_sigmoid (a-x)).comp x ((hasDerivAt_id' x).const_sub a)
    simpa only [V, Function.comp_def, mul_neg, neg_mul, mul_one] using h
  have dw : ∀ x, HasDerivAt W (W x * (1 - W x)) x := by
    intro x
    simpa only [W, Function.comp_def, mul_one] using
      (hasDerivAt_sigmoid (b+x)).comp x ((hasDerivAt_id' x).const_add b)
  have lv : Tendsto V atTop (𝓝 0) := by
    simp only [V, sub_eq_add_neg]
    exact tendsto_sigmoid_atBot.comp (tendsto_const_nhds.add_atBot tendsto_neg_atTop_atBot)
  have lw : Tendsto W atTop (𝓝 1) :=
    tendsto_sigmoid_atTop.comp (tendsto_const_nhds.add_atTop tendsto_id)
  refine ⟨⟨fun x => q * ((1 - V x) * (1 - W x)), V, W, ?_, ?_, ?_, ?_,
    fun _ => sigmoid_pos _, fun _ => sigmoid_pos _, ?_, dv, dw, ?_, lv, lw⟩⟩
  · simp only [V, W, sub_zero, add_zero, ha, hb, q]
    exact div_mul_cancel₀ _ (mul_pos (sub_pos.mpr hv.2) (sub_pos.mpr hw.2)).ne'
  · simpa only [V, sub_zero] using ha
  · simpa only [W, add_zero] using hb
  · intro x
    exact mul_pos hq (mul_pos (sub_pos.mpr (sigmoid_lt_one _))
      (sub_pos.mpr (sigmoid_lt_one _)))
  · intro x
    convert (((dv x).const_sub 1).fun_mul ((dw x).const_sub 1)).const_mul q using 1
    ring
  · simpa using (((lv.const_sub 1).mul (lw.const_sub 1)).const_mul q)

variable (p : Trajectory u v w)

theorem rho_pos (x : ℝ) : 0 < rho (p.U x) (p.V x) (p.W x) :=
  sqrt_pos.mpr (mul_pos (mul_pos (p.posU x) (p.posV x)) (p.posW x))

theorem dRho (x : ℝ) :
    HasDerivAt (fun y => rho (p.U y) (p.V y) (p.W y))
      (rho (p.U x) (p.V x) (p.W x) * (p.V x - p.W x)) x := by
  have hp := mul_pos (mul_pos (p.posU x) (p.posV x)) (p.posW x)
  unfold rho
  convert (((p.dU x).fun_mul (p.dV x)).fun_mul (p.dW x)).sqrt hp.ne' using 1
  apply (eq_div_iff (mul_pos (by norm_num : 0 < (2 : ℝ)) (sqrt_pos.mpr hp)).ne').mpr
  calc
    _ = √(p.U x * p.V x * p.W x) ^ 2 * (2 * (p.V x - p.W x)) := by ring
    _ = _ := by rw [sq_sqrt hp.le]; ring

theorem chi_eq (x : ℝ) : chi (p.U x) (p.V x) (p.W x) = chi u v w := by
  have hd : ∀ z, HasDerivAt (fun y => chi (p.U y) (p.V y) (p.W y)) 0 z := by
    intro z
    have h := ((((p.dU z).const_sub 1).fun_sub (p.dV z)).fun_sub (p.dW z)).fun_div
      ((p.dRho z).const_mul 2) (mul_pos (by norm_num : 0 < (2 : ℝ)) (p.rho_pos z)).ne'
    convert! h using 1
    ring
  simpa only [p.hu, p.hv, p.hw] using
    is_const_of_deriv_eq_zero (fun z => (hd z).differentiableAt) (fun z => (hd z).deriv) x 0

theorem mu_eq (x : ℝ) : mu (p.U x) (p.V x) (p.W x) = mu u v w := by
  have hd : ∀ z, HasDerivAt (fun y => mu (p.U y) (p.V y) (p.W y)) 0 z := by
    intro z
    have h := ((p.dU z).fun_div (p.dRho z) (p.rho_pos z).ne').log
      (div_pos (p.posU z) (p.rho_pos z)).ne'
    convert! h using 1
    ring
  simpa only [p.hu, p.hv, p.hw] using
    is_const_of_deriv_eq_zero (fun z => (hd z).differentiableAt) (fun z => (hd z).deriv) x 0

theorem reg (h : Reg u v w) (x : ℝ) : Reg (p.U x) (p.V x) (p.W x) :=
  reg_of_chi_gt (p.posU x) (p.posV x) (p.posW x) ((p.chi_eq x).symm ▸ h.chi_gt)

/-- The moving second logarithm is determined by the last coordinate. -/
theorem muV_eq (h : Reg u v w) (x : ℝ) :
    mu (p.V x) (p.W x) (p.U x) = -mu u v w - log (p.W x) := by
  linarith only [(p.reg h x).cycle.cycle.mu_add, p.mu_eq x]

theorem muW_eq (h : Reg u v w) (x : ℝ) :
    mu (p.W x) (p.U x) (p.V x) = -mu u v w - log (p.V x) := by
  linarith only [(p.reg h x).cycle.mu_add, p.mu_eq x]

theorem dMuV (h : Reg u v w) (x : ℝ) :
    HasDerivAt (fun y => mu (p.V y) (p.W y) (p.U y)) (-(1 - p.W x)) x := by
  have hd := ((p.dW x).log (p.posW x).ne').const_sub (-mu u v w)
  rw [mul_div_cancel_left₀ _ (p.posW x).ne'] at hd
  exact hd.congr_of_eventuallyEq (Eventually.of_forall (p.muV_eq h))

theorem dMuW (h : Reg u v w) (x : ℝ) :
    HasDerivAt (fun y => mu (p.W y) (p.U y) (p.V y)) (1 - p.V x) x := by
  have hd := ((p.dV x).log (p.posV x).ne').const_sub (-mu u v w)
  rw [neg_mul, neg_div, neg_neg, mul_div_cancel_left₀ _ (p.posV x).ne'] at hd
  exact hd.congr_of_eventuallyEq (Eventually.of_forall (p.muW_eq h))

theorem limMuV (h : Reg u v w) :
    Tendsto (fun x => mu (p.V x) (p.W x) (p.U x)) atTop (𝓝 (-mu u v w)) := by
  have ht := (p.limW.log one_ne_zero).const_sub (-mu u v w)
  rw [log_one, sub_zero] at ht
  exact ht.congr' (Eventually.of_forall fun x => (p.muV_eq h x).symm)

theorem limMuW (h : Reg u v w) :
    Tendsto (fun x => mu (p.W x) (p.U x) (p.V x)) atTop atTop := by
  have hv : Tendsto p.V atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨p.limV, Eventually.of_forall p.posV⟩
  simp_rw [p.muW_eq h, sub_eq_add_neg]
  exact tendsto_const_nhds.add_atTop
    (tendsto_neg_atBot_atTop.comp (tendsto_log_nhdsGT_zero.comp hv))

end Trajectory

end ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop
