import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.FluxField
import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.Bound

/-!
# Bounds for the regularized flux

Both normal components are bounded uniformly in the normal coordinate `a`
by a constant times `1 + |log b|`. The bound on the logarithmic increment
keeps a factor of the distance to the upper corner. The difference of
the reciprocals of the two denominators stays bounded there.
-/

noncomputable section
namespace ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop

open Set Real MeasureTheory Filter

variable {a b t u v w : ℝ}

private theorem corner_pos_aux (hv : 0 < v) (hw : 0 < w)
    (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) : 0 < corner v w a b := by
  have := sub_pos.mpr ha.2
  have := sub_pos.mpr hb.2
  unfold corner
  positivity

private theorem denom_w_lower (hv : 0 < v) (hw1 : w < 1)
    (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) :
    w * (1-a) ≤ denom v w a b := by
  have ha₀ := ha.1
  have ha₁ := sub_pos.mpr ha.2
  have hb₁ := sub_pos.mpr hb.2
  have hw₁ := sub_pos.mpr hw1
  refine sub_nonneg.mp ?_
  rw [show denom v w a b - w * (1-a) = ((1-w) * (1-a) + v * a) * (1-b) by
    unfold denom; ring]
  positivity

private theorem denom_gap_bound (hv : 0 < v) (hv1 : v < 1) (hw : 0 < w) (hw1 : w < 1)
    (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) :
    |(denom v w a b)⁻¹ - (corner v w a b)⁻¹| ≤ 1 / (v*w) := by
  have hD := corner_pos_aux hv hw ha hb
  have hN := denom_pos hv hw ha hb
  have ha₁ := sub_pos.mpr ha.2
  have hb₁ := sub_pos.mpr hb.2
  rw [show (denom v w a b)⁻¹ - (corner v w a b)⁻¹ =
      (corner v w a b - denom v w a b) / (denom v w a b * corner v w a b) by
        field_simp,
    abs_div, abs_of_pos (mul_pos hN hD),
    div_le_div_iff₀ (mul_pos hN hD) (mul_pos hv hw), one_mul]
  have hdiff : |corner v w a b - denom v w a b| ≤ (1-a) * (1-b) := by
    rw [show corner v w a b - denom v w a b =
        (v+w-1)*((1-a)*(1-b)) by unfold corner denom; ring,
      abs_mul, abs_of_pos (mul_pos ha₁ hb₁)]
    exact mul_le_of_le_one_left (by positivity) (abs_le.mpr ⟨by linarith, by linarith⟩)
  calc
    _ ≤ (1-a)*(1-b) * (v*w) := mul_le_mul_of_nonneg_right hdiff (by positivity)
    _ = (w*(1-a)) * (v*(1-b)) := by ring
    _ ≤ _ := mul_le_mul (denom_w_lower hv hw1 ha hb)
      (le_add_of_nonneg_left (by positivity : 0 ≤ w*(1-a))) (by positivity) hN.le

private theorem slope_mul_sub (hu : 0 < u) (hu1 : u < 1)
    (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) (t : ℝ) :
    (1 - u*a*b) * (t * slopeL (u*a*b) - slopeL u) =
      (-t * log a - t * log b) - (1 - t + u * (t-a*b)) * slopeL u := by
  have a₀ := ha.1
  have b₀ := hb.1
  have hab : u*a*b ≤ u := (mul_le_of_le_one_right (mul_pos hu a₀).le hb.2.le).trans
    (mul_le_of_le_one_right hu.le ha.2.le)
  have he : ∀ x < (1 : ℝ), (1 - x) * slopeL x = -log x := by
    intro x hx
    rw [slopeL, dslope_of_ne _ hx.ne, slope_def_field, log_one, sub_zero, ← neg_div_neg_eq,
      neg_sub, mul_div_cancel₀ _ (sub_pos.mpr hx).ne']
  have hs := he _ (hab.trans_lt hu1)
  rw [log_mul (mul_pos hu a₀).ne' b₀.ne', log_mul hu.ne' a₀.ne'] at hs
  linear_combination t * hs - t * he u hu1

private def fluxLog (u b : ℝ) : ℝ := (1 + |log b| + |slopeL u|) / (1-u)

/-- Both weights `t = a` and `t = a*b` obey the same increment estimate. -/
private theorem slope_weight_bound (hu : 0 < u) (hu1 : u < 1)
    (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) (ht : a*b ≤ t) (ht' : t ≤ a) :
    |t * slopeL (u*a*b) - slopeL u| ≤ ((1-a)+(1-b)) * fluxLog u b := by
  have ht₀ := (mul_pos ha.1 hb.1).trans_le ht
  have ht₁ := (ht'.trans ha.2.le)
  have ha₁ := sub_pos.mpr ha.2
  have hb₁ := sub_pos.mpr hb.2
  have hab : u*a*b ≤ u := (mul_le_of_le_one_right (mul_pos hu ha.1).le hb.2.le).trans
    (mul_le_of_le_one_right hu.le ha.2.le)
  have hfactor : |1-t+u*(t-a*b)| ≤ (1-a)+(1-b) := by
    rw [abs_of_nonneg (add_nonneg (sub_nonneg.mpr ht₁) (mul_nonneg hu.le (sub_nonneg.mpr ht)))]
    linarith only [mul_le_of_le_one_left (sub_nonneg.mpr ht) hu1.le,
      mul_nonneg ha₁.le hb₁.le]
  have hlogs : |-t * log a - t * log b| ≤ ((1-a)+(1-b)) * (1 + |log b|) := by
    have hla := log_nonpos ha.1.le ha.2.le
    have hlb := log_nonpos hb.1.le hb.2.le
    rw [abs_of_nonneg (sub_nonneg.mpr (le_trans
      (mul_nonpos_of_nonneg_of_nonpos ht₀.le hlb) (mul_nonneg_of_nonpos_of_nonpos
        (neg_nonpos.mpr ht₀.le) hla))), abs_of_nonpos hlb]
    linarith only [mul_le_mul_of_nonpos_right ht' hla, mul_le_mul_of_nonpos_right ht₁ hlb,
      self_sub_one_le_mul_log ha.1.le, self_sub_one_le_mul_log hb.1.le,
      mul_nonpos_of_nonneg_of_nonpos ha₁.le hlb]
  have h1 := sub_pos.mpr hu1
  rw [fluxLog, ← mul_div_assoc, le_div_iff₀ h1, mul_comm]
  calc
    _ ≤ (1-u*a*b) * |t * slopeL (u*a*b) - slopeL u| :=
      mul_le_mul_of_nonneg_right (sub_le_sub_left hab 1) (abs_nonneg _)
    _ = |(1-u*a*b) * (t * slopeL (u*a*b) - slopeL u)| := by
      rw [abs_mul, abs_of_pos (sub_pos.mpr (hab.trans_lt hu1))]
    _ ≤ _ := by
      rw [slope_mul_sub hu hu1 ha hb]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, mul_add ((1-a)+(1-b))]
      exact add_le_add hlogs (mul_le_mul_of_nonneg_right hfactor (abs_nonneg _))

private theorem fluxLog_integrable (u : ℝ) :
    IntervalIntegrable (fluxLog u) volume 0 1 := by
  unfold fluxLog
  exact ((intervalIntegrable_const.add intervalIntegral.intervalIntegrable_log'.abs).add
    intervalIntegrable_const).div_const _

private def fluxWeight (u v w b : ℝ) :=
  (w⁻¹ + v⁻¹) * fluxLog u b + |slopeL u| * (1/(v*w))

private theorem fluxWeight_integrable (u v w : ℝ) :
    IntervalIntegrable (fluxWeight u v w) volume 0 1 :=
  ((fluxLog_integrable u).const_mul _).add intervalIntegrable_const

private theorem residual_bound (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hv1 : v < 1)
    (hw : 0 < w) (hw1 : w < 1)
    (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) (ht : a*b ≤ t) (ht' : t ≤ a) :
    |t * slopeL (u*a*b) / denom v w a b - slopeL u / corner v w a b| ≤ fluxWeight u v w b := by
  have hu₁ := sub_pos.mpr hu1
  have hN := denom_pos hv hw ha hb
  have hs : 0 ≤ fluxLog u b := by unfold fluxLog; positivity
  have hx : (1-a) / denom v w a b ≤ w⁻¹ := by
    rw [div_le_iff₀ hN, ← mul_le_mul_iff_right₀ hw, mul_inv_cancel_left₀ hw.ne']
    exact denom_w_lower hv hw1 ha hb
  have hy : (1-b) / denom v w a b ≤ v⁻¹ := by
    rw [div_le_iff₀ hN, ← mul_le_mul_iff_right₀ hv, mul_inv_cancel_left₀ hv.ne']
    have h := denom_w_lower hw hv1 hb ha
    rwa [show denom w v b a = denom v w a b by unfold denom; ring] at h
  rw [show t * slopeL (u*a*b) / denom v w a b - slopeL u / corner v w a b =
    (t * slopeL (u*a*b) - slopeL u) / denom v w a b +
      slopeL u * ((denom v w a b)⁻¹ - (corner v w a b)⁻¹) by
        simp only [div_eq_mul_inv]; ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_of_pos hN]
    refine (div_le_div_of_nonneg_right (slope_weight_bound hu hu1 ha hb ht ht') hN.le).trans ?_
    rw [mul_div_right_comm, add_div]
    exact mul_le_mul_of_nonneg_right (add_le_add hx hy) hs
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (denom_gap_bound hv hv1 hw hw1 ha hb) (abs_nonneg _)

theorem edgeA_bound (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hv1 : v < 1)
    (hw : 0 < w) (hw1 : w < 1) :
    ∃ g : ℝ → ℝ, IntegrableOn g (Ioo 0 1) ∧
      ∀ a ∈ Ioo 0 1, ∀ b ∈ Ioo 0 1, |edgeA u v w a b| ≤ g b := by
  refine ⟨fun b => v * fluxWeight u v w b,
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      ((fluxWeight_integrable u v w).const_mul _), ?_⟩
  intro a ha b hb
  rw [show edgeA u v w a b = v * (a * slopeL (u*a*b) / denom v w a b -
    slopeL u / corner v w a b) by unfold edgeA kern; ring, abs_mul, abs_of_pos hv]
  exact mul_le_mul_of_nonneg_left (residual_bound hu hu1 hv hv1 hw hw1 ha hb
    (mul_le_of_le_one_right ha.1.le hb.2.le) le_rfl) hv.le

theorem edgeB_bound (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hv1 : v < 1)
    (hw : 0 < w) (hw1 : w < 1) :
    ∃ g : ℝ → ℝ, IntegrableOn g (Ioo 0 1) ∧
      ∀ a ∈ Ioo 0 1, ∀ b ∈ Ioo 0 1, |edgeB u v w a b| ≤ g b := by
  refine ⟨fun b => w⁻¹ * fluxWeight u v w b + w⁻¹ * (|slopeL u| * (1/(v*w))),
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (((fluxWeight_integrable u v w).const_mul _).add intervalIntegrable_const), ?_⟩
  intro a ha b hb
  have ha₁ := sub_pos.mpr ha.2
  have hb₁ := sub_pos.mpr hb.2
  have hN := denom_pos hv hw ha hb
  have hD := corner_pos_aux hv hw ha hb
  have hx : (1-a) / denom v w a b ≤ w⁻¹ := by
    rw [div_le_iff₀ hN, ← mul_le_mul_iff_right₀ hw, mul_inv_cancel_left₀ hw.ne']
    exact denom_w_lower hv hw1 ha hb
  have hd : (1-a) / corner v w a b ≤ w⁻¹ := by
    rw [div_le_iff₀ hD, ← mul_le_mul_iff_right₀ hw, mul_inv_cancel_left₀ hw.ne']
    exact le_add_of_nonneg_right (by positivity : 0 ≤ v*(1-b))
  rw [show edgeB u v w a b =
    (1-a) / denom v w a b *
      (a*b * slopeL (u*a*b) / denom v w a b - slopeL u / corner v w a b) +
    (1-a) / corner v w a b *
      (slopeL u * ((denom v w a b)⁻¹ - (corner v w a b)⁻¹)) by
        simp only [edgeB, div_eq_mul_inv]; ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_pos (div_pos ha₁ hN)]
    exact mul_le_mul hx (residual_bound hu hu1 hv hv1 hw hw1 ha hb le_rfl
      (mul_le_of_le_one_right ha.1.le hb.2.le)) (abs_nonneg _) (by positivity)
  · rw [abs_mul, abs_of_pos (div_pos ha₁ hD), abs_mul]
    exact mul_le_mul hd (mul_le_mul_of_nonneg_left (denom_gap_bound hv hv1 hw hw1 ha hb)
      (abs_nonneg _)) (by positivity) (by positivity)

end ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop
