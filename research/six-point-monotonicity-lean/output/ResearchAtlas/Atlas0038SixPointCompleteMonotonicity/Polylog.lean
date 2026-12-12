module

public import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.Definition
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

/-! # The real polylogarithm used in Atlas 38

At each step replace the integrand by its continuous extension at zero.
This works on the full branch x < 1, including x less than -1 in GSVV.
-/

public section

namespace ResearchAtlas.Atlas0038SixPointCompleteMonotonicity

open Set Filter MeasureTheory
open scoped ContDiff Topology

theorem polylog_zero (m : ℕ) : polylog m 0 = 0 := by
  match m with
  | 0 | 1 | _ + 2 => simp [polylog]

private theorem polylog_integral (n : ℕ) (x : ℝ) :
    polylog (n + 2) x = ∫ t in (0 : ℝ)..x, dslope (polylog (n + 1)) 0 t := by
  rw [polylog]
  refine intervalIntegral.integral_congr_ae ?_
  have h0 : ∀ᵐ (t : ℝ), t ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [h0] with t ht _
  simp [dslope_of_ne _ ht, slope_def_field, polylog_zero]

private theorem polylog_step (n : ℕ) (hd : ∀ x < (1 : ℝ), DifferentiableAt ℝ (polylog (n+1)) x)
    {x : ℝ} (hx : x < 1) :
    HasDerivAt (polylog (n + 2)) (dslope (polylog (n + 1)) 0 x) x := by
  have hc : ContinuousOn (dslope (polylog (n + 1)) 0) (Iio 1) :=
    (continuousOn_dslope (Iio_mem_nhds zero_lt_one)).mpr
      ⟨fun t ht => (hd t ht).continuousAt.continuousWithinAt, hd 0 zero_lt_one⟩
  have hsub : uIcc (0 : ℝ) x ⊆ Iio 1 := fun _ ht =>
    lt_of_le_of_lt ht.2 (max_lt zero_lt_one hx)
  rw [show polylog (n+2) = _ from funext (polylog_integral n)]
  exact intervalIntegral.integral_hasDerivAt_right (hc.mono hsub).intervalIntegrable
    (hc.stronglyMeasurableAtFilter isOpen_Iio x hx) (hc.continuousAt (Iio_mem_nhds hx))

theorem polylog_differentiable (n : ℕ) {x : ℝ} (hx : x < 1) :
    DifferentiableAt ℝ (polylog (n+1)) x := by
  induction n generalizing x with
  | zero =>
    have h : 1 - x ≠ 0 := by linarith
    simp only [zero_add, show polylog 1 = (fun t => -Real.log (1-t)) from by
      funext t; rw [polylog]]
    fun_prop (disch := exact h)
  | succ n ih => exact (polylog_step n (fun _ ht => ih ht) hx).differentiableAt

/-- Differential recursion away from zero, on both sides of the base point. -/
theorem polylog_hasDerivAt (n : ℕ) {x : ℝ} (hx : x < 1) (hx0 : x ≠ 0) :
    HasDerivAt (polylog (n + 2)) (polylog (n + 1) x / x) x := by
  simpa only [dslope_of_ne _ hx0, slope_def_field, polylog_zero, sub_zero] using
    polylog_step n (fun _ ht => polylog_differentiable n ht) hx

/-- All nonzero polylogarithm arguments used by the two Atlas coefficients
lie in this domain. -/
theorem polylog_contDiffAt (m : ℕ) {x : ℝ} (hx : x < 1) (hx0 : x ≠ 0) :
    ContDiffAt ℝ ∞ (polylog m) x := by
  have h : 1 - x ≠ 0 := by linarith
  induction m generalizing x with
  | zero =>
    rw [show polylog 0 = (fun t => t / (1-t)) from by funext t; rw [polylog]]
    fun_prop (disch := exact h)
  | succ n ih =>
    cases n with
    | zero =>
      rw [show polylog 1 = (fun t => -Real.log (1-t)) from by funext t; rw [polylog]]
      fun_prop (disch := exact h)
    | succ n =>
      let s := Iio (1 : ℝ) ∩ {t | t ≠ 0}
      have hs : IsOpen s := isOpen_Iio.inter isOpen_ne
      have hp : ContDiffOn ℝ ∞ (polylog (n+1)) s := by
        intro t ht
        exact (ih ht.1 ht.2 (sub_ne_zero.mpr (ne_of_gt ht.1))).contDiffWithinAt
      have hc : ContDiffOn ℝ ∞ (polylog (n+2)) s := by
        refine (contDiffOn_infty_iff_deriv_of_isOpen hs).mpr ⟨?_, ?_⟩
        · exact fun _ ht => (polylog_differentiable _ ht.1).differentiableWithinAt
        · exact (hp.div contDiffOn_id (fun _ ht => ht.2)).congr fun _ ht =>
            (polylog_hasDerivAt n ht.1 ht.2).deriv
      exact hc.contDiffAt (hs.mem_nhds ⟨hx,hx0⟩)

theorem yTerm_contDiffAt {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    ContDiffAt ℝ ∞ yTerm x := by
  unfold yTerm
  have hli := polylog_contDiffAt 2 (show 1 - x < 1 by linarith) (sub_ne_zero.mpr hx1.ne')
  exact (hli.comp x (contDiffAt_const.sub contDiffAt_id)).add
    (((contDiffAt_id.log hx.ne').pow 2).div_const 2)

end ResearchAtlas.Atlas0038SixPointCompleteMonotonicity
