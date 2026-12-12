import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integrable bounds for the hexagon

The two logarithmic singularities at the axes are separated from the two
inverse square roots at the upper edges. Lower bounds for the denominator
can use separate lower bounds for the two parameters. This distinction is
essential when only one of the parameters approaches zero along the flow.
-/

noncomputable section

namespace ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop

open Set Real MeasureTheory Filter

def major (a b : ℝ) : ℝ := (1 + |log a| + |log b|) / (√(1-a) * √(1-b))

theorem major_nonneg (a b : ℝ) : 0 ≤ major a b := by
  unfold major
  positivity

private theorem inv_sqrt_integrable :
    IntervalIntegrable (fun x : ℝ => (√(1 - x))⁻¹) volume 0 1 := by
  have h := intervalIntegral.intervalIntegrable_rpow' (a := 1) (b := 0)
    (r := -(1 / 2)) (by norm_num)
  simpa only [sub_self, sub_zero, Real.rpow_neg_eq_inv_rpow, ← Real.sqrt_eq_rpow,
    Real.sqrt_inv] using h.comp_sub_left 1

private theorem log_inv_sqrt_integrable :
    IntervalIntegrable (fun x : ℝ => |log x| * (√(1 - x))⁻¹) volume 0 1 := by
  refine IntervalIntegrable.trans (b := 1 / 2) ?_ ?_
  · refine intervalIntegral.intervalIntegrable_log'.abs.mul_continuousOn ?_
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact (continuousOn_const.sub continuousOn_id).sqrt.inv₀ fun x hx =>
      (Real.sqrt_pos.2 (by linarith [hx.2] : 0 < 1 - x)).ne'
  · have h : IntervalIntegrable (fun x : ℝ => (√(1 - x))⁻¹) volume (1 / 2) 1 := by
      apply inv_sqrt_integrable.mono_set
      rw [uIcc_of_le (by norm_num : (1 : ℝ) / 2 ≤ 1), uIcc_of_le zero_le_one]
      exact Icc_subset_Icc (by norm_num) le_rfl
    refine h.continuousOn_mul ?_
    rw [uIcc_of_le (by norm_num : (1 : ℝ) / 2 ≤ 1)]
    exact (continuousOn_id.log fun x hx => (show 0 < x by linarith [hx.1]).ne').abs

theorem major_integrable : IntegrableOn (fun p : ℝ × ℝ => major p.1 p.2) box := by
  have h : Integrable (fun x : ℝ => (√(1 - x))⁻¹) (volume.restrict (Ioo 0 1)) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp inv_sqrt_integrable
  have hl : Integrable (fun x : ℝ => |log x| * (√(1 - x))⁻¹)
      (volume.restrict (Ioo 0 1)) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp log_inv_sqrt_integrable
  rw [IntegrableOn, box, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
  refine (((h.mul_prod h).add (hl.mul_prod h)).add (h.mul_prod hl)).congr ?_
  filter_upwards with p
  simp only [Pi.add_apply, major, div_eq_mul_inv, mul_inv]
  ring

variable {a b u v w d e : ℝ}

theorem denom_pos (hv : 0 < v) (hw : 0 < w)
    (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) : 0 < denom v w a b := by
  have ha₀ := ha.1
  have hb₀ := hb.1
  have ha₁ := sub_pos.mpr ha.2
  have hb₁ := sub_pos.mpr hb.2
  unfold denom
  positivity

private theorem denom_ge_mul (hd1 : d ≤ 1) (hv : d ≤ v) (hw : 0 < w)
    (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) : d * (1-b) ≤ denom v w a b := by
  have ha₀ := ha.1
  have hb₀ := hb.1
  have ha₁ := sub_pos.mpr ha.2
  have hb₁ := sub_pos.mpr hb.2
  have hd' := sub_nonneg.mpr hd1
  have hv' := sub_nonneg.mpr hv
  refine sub_nonneg.mp ?_
  rw [show denom v w a b - d * (1-b) =
      ((1-d)*(1-a) + (v-d)*a)*(1-b) + w*b*(1-a) by unfold denom; ring]
  positivity

/-- A geometric mean of the separate affine lower bounds. -/
theorem denom_ge_sqrt (hd : 0 < d) (hd1 : d ≤ 1) (he : 0 < e) (he1 : e ≤ 1)
    (hv : d ≤ v) (hw : e ≤ w) (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) :
    √d * √e * (√(1-a) * √(1-b)) ≤ denom v w a b := by
  have ha₁ := sub_pos.mpr ha.2
  have hb₁ := sub_pos.mpr hb.2
  have hv₀ := hd.trans_le hv
  have hw₀ := he.trans_le hw
  have hN := denom_pos hv₀ hw₀ ha hb
  have h₁ := denom_ge_mul hd1 hv hw₀ ha hb
  have h₂ := denom_ge_mul he1 hw hv₀ hb ha
  rw [show denom w v b a = denom v w a b by unfold denom; ring] at h₂
  calc
    _ = √(d * (1-b) * (e * (1-a))) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hd.le, Real.sqrt_mul he.le]
      ring
    _ ≤ denom v w a b := (Real.sqrt_le_left hN.le).mpr <| by
      rw [sq]
      exact mul_le_mul h₁ h₂ (by positivity) hN.le

theorem major_div_denom (hd : 0 < d) (hd1 : d ≤ 1) (hv : d ≤ v) (hw : d ≤ w)
    (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) :
    (1 + |log a| + |log b|) / denom v w a b ≤ d⁻¹ * major a b := by
  have h := denom_ge_sqrt hd hd1 hd hd1 hv hw ha hb
  rw [Real.mul_self_sqrt hd.le] at h
  have ha₁ := sub_pos.mpr ha.2
  have hb₁ := sub_pos.mpr hb.2
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) h).trans_eq ?_
  rw [major, div_eq_mul_inv, mul_inv, div_eq_mul_inv]
  ring

theorem slopeL_le_log (hu : 0 < u) (hu1 : u < 1)
    (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) :
    slopeL (u*a*b) ≤ (|log u| + |log a| + |log b|) / (1-u) := by
  have ht : u*a*b ≤ u := (mul_le_of_le_one_right (mul_pos hu ha.1).le hb.2.le).trans
    (mul_le_of_le_one_right hu.le ha.2.le)
  rw [slopeL, dslope_of_ne _ (ht.trans_lt hu1).ne, slope_def_field, log_one, sub_zero,
    ← neg_div_neg_eq, neg_sub, log_mul (mul_pos hu ha.1).ne' hb.1.ne', log_mul hu.ne' ha.1.ne']
  refine div_le_div₀ (by positivity) ?_ (sub_pos.mpr hu1) (sub_le_sub_left ht 1)
  linarith [neg_le_abs (log u), neg_le_abs (log a), neg_le_abs (log b)]

/-- Near the flow endpoint only one parameter of the denominator can be
small. Retaining its square root suffices after multiplication by `rho`. -/
theorem kern_flow_bound (hu : 0 < u) (hu1 : u ≤ 1 / 2) (hv : 0 < v) (hv1 : v < 1)
    (hw : 1 / 2 ≤ w) (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) :
    |kern u v w a b| ≤ 4 * (1 + |log u|) / √v * major a b := by
  have ha₁ := sub_pos.mpr ha.2
  have hb₁ := sub_pos.mpr hb.2
  have ht : u*a*b ≤ u := (mul_le_of_le_one_right (mul_pos hu ha.1).le hb.2.le).trans
    (mul_le_of_le_one_right hu.le ha.2.le)
  have hu' : u < 1 := by linarith
  have hs : 0 ≤ slopeL (u*a*b) := by
    simpa [slopeL] using signed_log_slope 0 (mul_pos (mul_pos hu ha.1) hb.1) (ht.trans_lt hu')
  have hN := denom_ge_sqrt hv hv1.le (e := 1 / 4) (by norm_num) (by norm_num)
    (le_refl v) (show (1 : ℝ) / 4 ≤ w by linarith) ha hb
  rw [show (1 : ℝ) / 4 = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at hN
  have hlog : |log u| + |log a| + |log b| ≤ (1 + |log u|) * (1 + |log a| + |log b|) := by
    nlinarith [mul_nonneg (abs_nonneg (log u)) (abs_nonneg (log a)),
      mul_nonneg (abs_nonneg (log u)) (abs_nonneg (log b))]
  have hnum : slopeL (u*a*b) ≤ (1 + |log u|) * (1 + |log a| + |log b|) / (1/2) :=
    (slopeL_le_log hu hu' ha hb).trans (div_le_div₀ (by positivity) hlog (by norm_num)
      (by linarith))
  rw [kern, abs_of_nonneg (div_nonneg hs (denom_pos hv (by linarith) ha hb).le)]
  refine (div_le_div₀ (by positivity) hnum (by positivity) hN).trans_eq ?_
  unfold major
  rw [div_eq_mul_inv, mul_inv, mul_inv, mul_inv]
  ring

theorem phi_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ u v w : ℝ,
      0 < u → u ≤ 1/2 → 0 < v → v < 1 → 1/2 ≤ w → w < 1 →
      |phi u v w| ≤ K * (1 + |log u|) / √v := by
  let A := ∫ p in box, major p.1 p.2
  have hA : 0 ≤ A := integral_nonneg (fun p => major_nonneg p.1 p.2)
  refine ⟨4 * (A + 1), by positivity, ?_⟩
  intro u v w hu hu1 hv hv1 hw _
  have h := major_integrable.const_mul (4 * (1 + |log u|) / √v)
  calc
    |phi u v w| ≤ ∫ p in box, 4 * (1 + |log u|) / √v * major p.1 p.2 := by
      rw [phi, ← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le h ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
      rw [Real.norm_eq_abs]
      exact kern_flow_bound hu hu1 hv hv1 hw hp.1 hp.2
    _ = 4 * (1 + |log u|) / √v * A := integral_const_mul _ _
    _ ≤ 4 * (1 + |log u|) / √v * (A + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

end ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop
