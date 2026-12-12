import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.Basic
import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.MomentFermi
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The hexagon moment

Formula (4) follows by translating two Fermi–Dirac integrals on finite intervals.
Reflection gives the cubic term. The two upper endpoints tend independently to
infinity, so their contributions can then be combined using the first moment.
-/

noncomputable section

namespace ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop

open Set Filter Real MeasureTheory
open scoped Topology

private lemma moment_continuous {c : ℝ} (hc : 1 < c) :
    Continuous (fun s : ℝ => s ^ 2 / (c + cosh s)) :=
  (continuous_id.pow 2).div (continuous_const.add continuous_cosh)
    (fun s => (add_pos (zero_lt_one.trans hc) (cosh_pos s)).ne')

theorem moment_hasDerivAt {c : ℝ} (hc : 1 < c) (m : ℝ) :
    HasDerivAt (fun x => moment x c) (m ^ 2 / (c + cosh m)) m := by
  have h := moment_continuous hc
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

theorem moment_neg {c : ℝ} (_hc : 1 < c) (m : ℝ) : moment (-m) c = -moment m c := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := m)
    (fun s : ℝ => s ^ 2 / (c + cosh s))
  simp only [neg_sq, cosh_neg, neg_zero] at h
  unfold moment
  rw [intervalIntegral.integral_symm, ← h]

private lemma exp_integrable (k : ℕ) :
    IntegrableOn (fun s : ℝ => s ^ k * exp (-s)) (Ioi 0) := by
  simpa only [neg_mul, one_mul] using Fermi.laplace_integrable k one_pos

theorem moment_integrable {c : ℝ} (hc : 1 < c) :
    IntegrableOn (fun s : ℝ => s ^ 2 / (c + cosh s)) (Ioi 0) := by
  refine ((exp_integrable 2).const_mul 2).mono' (moment_continuous hc).aestronglyMeasurable ?_
  filter_upwards with s
  have hpos := add_pos (zero_lt_one.trans hc) (cosh_pos s)
  have hbound : exp s / 2 ≤ c + cosh s := by
    rw [cosh_eq]
    linarith [exp_pos (-s)]
  rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hpos.le)]
  calc
    s ^ 2 / (c + cosh s) ≤ s ^ 2 / (exp s / 2) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hbound
    _ = 2 * (s ^ 2 * exp (-s)) := by rw [exp_neg]; ring

theorem moment_tendsto {c : ℝ} (hc : 1 < c) :
    Tendsto (fun m => moment m c) atTop (𝓝 (fullMoment c)) :=
  intervalIntegral_tendsto_integral_Ioi 0 (moment_integrable hc) tendsto_id

private def shifted (d s : ℝ) : ℝ := (s + d) ^ 2 / (exp s + 1)

private lemma shifted_continuous (d : ℝ) : Continuous (shifted d) :=
  ((continuous_id.add continuous_const).pow 2).div (continuous_exp.add continuous_const)
    (fun s => (add_pos (exp_pos s) one_pos).ne')

private lemma shifted_integrable (d : ℝ) : IntegrableOn (shifted d) (Ioi 0) := by
  have hm := ((exp_integrable 2).const_mul 2).add ((exp_integrable 0).const_mul (2 * d ^ 2))
  refine hm.mono' (shifted_continuous d).aestronglyMeasurable ?_
  filter_upwards with s
  unfold shifted
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    (s+d)^2 / (exp s + 1) ≤ (s+d)^2 / exp s :=
      div_le_div_of_nonneg_left (sq_nonneg _) (exp_pos _) (le_add_of_nonneg_right zero_le_one)
    _ ≤ (2 * s^2 + 2 * d^2) / exp s :=
      div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (s-d)]) (exp_pos _).le
    _ = 2 * (s^2 * exp (-s)) + 2 * d^2 * (s ^ 0 * exp (-s)) := by rw [exp_neg]; ring

/-- The two translated distributions differ by the hyperbolic kernel. -/
private lemma shifted_sub (s t : ℝ) :
    shifted t (s-t) - shifted (-t) (s+t) =
      sinh t * (s^2 / (cosh t + cosh s)) := by
  unfold shifted
  rw [sub_add_cancel, add_neg_cancel_right, sinh_eq, cosh_eq, cosh_eq,
    exp_sub, exp_add, exp_neg, exp_neg]
  field_simp
  ring

private lemma translate (m t : ℝ) :
    sinh t * moment m (cosh t) =
      (∫ s in -t..m-t, shifted t s) - (∫ s in t..m+t, shifted (-t) s) := by
  have h₁ := intervalIntegral.integral_comp_sub_right (a := 0) (b := m) (shifted t) t
  have h₂ := intervalIntegral.integral_comp_add_right (a := 0) (b := m) (shifted (-t)) t
  rw [zero_sub] at h₁
  rw [zero_add] at h₂
  have hc₁ : Continuous (fun s : ℝ => shifted t (s-t)) :=
    (shifted_continuous t).comp (continuous_id.sub continuous_const)
  have hc₂ : Continuous (fun s : ℝ => shifted (-t) (s+t)) :=
    (shifted_continuous (-t)).comp (continuous_id.add continuous_const)
  rw [← h₁, ← h₂, ← intervalIntegral.integral_sub (hc₁.intervalIntegrable _ _)
    (hc₂.intervalIntegrable _ _), moment, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun s _ => (shifted_sub s t).symm

private lemma reflected (t : ℝ) :
    (∫ s in -t..0, shifted t s) + (∫ s in 0..t, shifted (-t) s) = t^3 / 3 := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := t) (shifted t)
  rw [neg_zero] at h
  have hneg : Continuous (fun s : ℝ => shifted t (-s)) :=
    (shifted_continuous t).comp continuous_id.neg
  rw [← h, ← intervalIntegral.integral_add (hneg.intervalIntegrable _ _)
    ((shifted_continuous (-t)).intervalIntegrable _ _)]
  calc
    _ = ∫ s in (0 : ℝ)..t, (t-s)^2 := by
      refine intervalIntegral.integral_congr fun s _ => ?_
      unfold shifted
      rw [exp_neg]
      field_simp
      ring
    _ = t^3 / 3 := by
      rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ 2) t,
        sub_self, sub_zero, integral_pow]
      norm_num

private lemma decompose (m t : ℝ) :
    sinh t * moment m (cosh t) =
      t^3 / 3 + ((∫ s in (0 : ℝ)..m-t, shifted t s) - (∫ s in (0 : ℝ)..m+t, shifted (-t) s)) := by
  have h₁ := intervalIntegral.integral_add_adjacent_intervals
    ((shifted_continuous t).intervalIntegrable (μ := volume) (-t) 0)
    ((shifted_continuous t).intervalIntegrable 0 (m-t))
  have h₂ := intervalIntegral.integral_add_adjacent_intervals
    ((shifted_continuous (-t)).intervalIntegrable (μ := volume) 0 t)
    ((shifted_continuous (-t)).intervalIntegrable t (m+t))
  rw [translate, ← h₁, ← h₂, ← reflected t]
  ring

private lemma shifted_integral_sub (t : ℝ) :
    (∫ s in Ioi (0 : ℝ), shifted t s) - (∫ s in Ioi (0 : ℝ), shifted (-t) s) =
      4 * t * (π^2 / 12) := by
  rw [← integral_sub (shifted_integrable t) (shifted_integrable (-t)),
    ← Fermi.first_moment, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun s _ => by unfold shifted; ring

/-- Formula (4). The endpoint at infinity fixes the polynomial in the root ratio. -/
theorem fullMoment_eq {t : ℝ} (ht : 0 < t) :
    Real.sinh t * fullMoment (Real.cosh t) = (t ^ 3 + Real.pi ^ 2 * t) / 3 := by
  have hminus : Tendsto (fun m : ℝ => m - t) atTop atTop := by
    simpa only [sub_eq_add_neg, id_eq] using tendsto_atTop_add_const_right atTop (-t) tendsto_id
  have hplus : Tendsto (fun m : ℝ => m + t) atTop atTop :=
    tendsto_atTop_add_const_right atTop t tendsto_id
  have h₁ := intervalIntegral_tendsto_integral_Ioi 0 (shifted_integrable t) hminus
  have h₂ := intervalIntegral_tendsto_integral_Ioi 0 (shifted_integrable (-t)) hplus
  have h := ((moment_tendsto (one_lt_cosh.mpr ht.ne')).const_mul (sinh t))
  have hlim := (h₁.sub h₂).const_add (t ^ 3 / 3)
  rw [shifted_integral_sub] at hlim
  have hval := tendsto_nhds_unique h (hlim.congr' (Eventually.of_forall fun m =>
    (decompose m t).symm))
  rw [hval]
  ring

end ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop
