import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.FluxTrace

/-!
# Corner fluxes for the hexagon

In (3) the trace at one cancels exactly against its swapped negative.
In (8) it is identically zero. The integrals of the model terms at zero
give `L(u) log(v/w)` and `L(u)/(vw)`. Thus at equal parameters the first
flux vanishes and the second is `L(u)/v²`.
-/

noncomputable section
namespace ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop

open Set Real MeasureTheory

variable {u v w : ℝ}

private theorem lower_den_pos (hv : 0 < v) (hw : 0 < w) :
    ∀ x ∈ uIcc (0 : ℝ) 1, 0 < w + v*(1-x) := by
  rw [uIcc_of_le zero_le_one]
  intro x hx
  have := sub_nonneg.mpr hx.2
  positivity

private theorem edgeA_integral (u : ℝ) (hv : 0 < v) (hw : 0 < w) :
    (∫ b in Ioo (0 : ℝ) 1, -(v * slopeL u / (w + v*(1-b)))) =
      slopeL u * log w - slopeL u * log (w+v) := by
  have hpos := lower_den_pos hv hw
  have hc : ContinuousOn (fun x => w + v*(1-x)) (uIcc (0 : ℝ) 1) := by fun_prop
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => slopeL u * log (w + v*(1-x)))]
  · simp
  · intro x hx
    have h := (((hasDerivAt_id' x).const_sub 1).const_mul v).const_add w
    refine ((h.log (hpos x hx).ne').const_mul (slopeL u)).congr_deriv ?_
    ring
  · exact ((continuousOn_const (c := v * slopeL u)).div hc
      (fun x hx => (hpos x hx).ne')).neg.intervalIntegrable

private theorem edgeB_integral (u : ℝ) (hv : 0 < v) (hw : 0 < w) :
    (∫ b in Ioo (0 : ℝ) 1, -(slopeL u / (w + v*(1-b))^2)) =
      -(slopeL u / (w*(w+v))) := by
  have hpos := lower_den_pos hv hw
  have hc : ContinuousOn (fun x => w + v*(1-x)) (uIcc (0 : ℝ) 1) := by fun_prop
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => (-slopeL u / v) * (w + v*(1-x))⁻¹)]
  · simp only [sub_zero, sub_self, mul_one, mul_zero, add_zero]
    field_simp
    ring
  · intro x hx
    have h := (((hasDerivAt_id' x).const_sub 1).const_mul v).const_add w
    refine ((h.fun_inv (hpos x hx).ne').const_mul (-slopeL u / v)).congr_deriv ?_
    field_simp
  · exact ((continuousOn_const (c := slopeL u)).div (hc.pow 2)
      (fun x hx => pow_ne_zero 2 (hpos x hx).ne')).neg.intervalIntegrable

/-- Integrated first-order identity (3), with the divergence supplied pointwise. -/
theorem fluxA (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hv1 : v < 1)
    (hw : 0 < w) (hw1 : w < 1) {D : ℝ × ℝ → ℝ} (hd : IntegrableOn D box)
    (hder : ∀ a ∈ Ioo (0 : ℝ) 1, ∀ b ∈ Ioo (0 : ℝ) 1,
      ∃ d e : ℝ, HasDerivAt (fun x => edgeA u v w x b) d a ∧
        HasDerivAt (fun y => -edgeA u w v y a) e b ∧ d + e = D (a,b)) :
    (∫ p in box, D p) = slopeL u * log (v/w) := by
  rw [integral_divergence_box (edgeA_data hu hu1 hv hv1 hw hw1)
    (edgeA_data hu hu1 hw hw1 hv hv1).neg hd hder,
    edgeA_integral u hv hw, integral_neg, integral_neg, edgeA_integral u hw hv,
    Real.log_div hv.ne' hw.ne', add_comm w v]
  ring

/-- Integrated second-order identity for (8), with the divergence supplied pointwise. -/
theorem fluxB (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hv1 : v < 1)
    (hw : 0 < w) (hw1 : w < 1) {D : ℝ × ℝ → ℝ} (hd : IntegrableOn D box)
    (hder : ∀ a ∈ Ioo (0 : ℝ) 1, ∀ b ∈ Ioo (0 : ℝ) 1,
      ∃ d e : ℝ, HasDerivAt (fun x => edgeB u v w x b) d a ∧
        HasDerivAt (fun y => edgeB u w v y a) e b ∧ d + e = D (a,b)) :
    (∫ p in box, D p) = slopeL u / (v*w) := by
  rw [integral_divergence_box (edgeB_data hu hu1 hv hv1 hw hw1)
    (edgeB_data hu hu1 hw hw1 hv hv1) hd hder, edgeB_integral u hv hw, edgeB_integral u hw hv,
    integral_zero, add_comm w v]
  field_simp
  ring

end ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop
