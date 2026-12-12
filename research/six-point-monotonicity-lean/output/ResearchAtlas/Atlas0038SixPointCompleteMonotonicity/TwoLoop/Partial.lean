import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.Axis
import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.Gradient
import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.Identification

/-!
# Distinct-coordinate derivatives of the two-loop coefficient

Use (3) after differentiating in v, or differentiate the uneliminated
logarithm in w and apply the second corner identity. The order of these
operations matters for the positive forms (7) and (8).
-/

noncomputable section

namespace ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop

open Real Filter
open scoped Topology

variable {u v w : ℝ}

/-- Equation (6), now entirely in terms of the given coefficient and the positive integral. -/
theorem coefficient_gradient (h : Reg u v w) :
    HasDerivAt (fun x => coefficient (x,v,w))
      (-(scalarTerm u v w + (1 + (1-v-w)/u) * phi u v w) / 4) u :=
  gradient_of_identification h (phi_identification h)

theorem step_u (h : Reg u v w) :
    step .u coefficient (u,v,w) =
      (scalarTerm u v w + (1 + (1-v-w)/u) * phi u v w) / 4 := by
  change -deriv (fun x => coefficient (x,v,w)) u = _
  rw [(coefficient_gradient h).deriv]
  ring

private theorem log_v (hv : 0 < v) (hw : 0 < w) :
    HasDerivAt (fun y => log (y/w)) (1/v) v := by
  refine (((hasDerivAt_id' v).div_const w).log (div_pos hv hw).ne').congr_deriv ?_
  field_simp

private theorem log_w (hv : 0 < v) (hw : 0 < w) :
    HasDerivAt (fun z => log (v/z)) (-1/w) w := by
  have hr := (hasDerivAt_const w v).fun_div (hasDerivAt_id' w) hw.ne'
  refine (hr.log (div_pos hv hw).ne').congr_deriv ?_
  field_simp
  ring

private theorem scalar_v (h : Reg u v w) :
    HasDerivAt (fun y => scalarTerm u y w) (slopeL u * log (v/w) / (u*v)) v := by
  have hd := ((((log_v h.v_pos h.w_pos).fun_pow 2).div_const 2).const_add
    (log u ^ 2 / 6)).add_const (Real.pi ^ 2 / 3)
  refine ((((hd.const_mul (log u)).add_const (2 * polylog 3 (1 - u⁻¹))).fun_neg).div_const
    (u * (1-u))).congr_deriv ?_
  have hu := h.u_pos
  have hv := h.v_pos
  have hu₁ := sub_ne_zero.mpr h.u_lt.ne
  have hu₂ := sub_ne_zero.mpr h.u_lt.ne'
  rw [slopeL, dslope_of_ne _ h.u_lt.ne, slope_def_field, log_one, sub_zero]
  norm_num
  field_simp
  ring

/-- The intermediate identity after applying the second coordinate derivative. -/
def pairRaw (u v w : ℝ) : ℝ :=
  (-slopeL u * log (v/w) / v + phi u v w + (1+u-v-w) * jet 0 1 0 u v w) / u

theorem step_vu_raw (h : Reg u v w) :
    step .v (step .u coefficient) (u,v,w) = pairRaw u v w / 4 := by
  have hp := phi_curve (U := fun _ => u) (V := fun y => y) (W := fun _ => w)
    h (hasDerivAt_const v u) (hasDerivAt_id' v) (hasDerivAt_const v w)
  have ht := ((((hasDerivAt_id' v).const_sub 1).sub_const w).div_const u).const_add 1
  have hd := ((scalar_v h).fun_add (ht.fun_mul hp)).div_const 4
  have hstep := hd.congr_of_eventuallyEq (f₁ := fun y => step .u coefficient (u,y,w))
    (h.eventually_v.mono fun _ hy => step_u hy)
  change -deriv (fun y => step .u coefficient (u,y,w)) v = _
  rw [hstep.deriv, pairRaw]
  have hu := h.u_pos
  have hv := h.v_pos
  norm_num
  field_simp
  ring

/-- Equation (7). The coefficient of the second kernel has a fixed sign at fixed w. -/
theorem step_vu (h : Reg u v w) :
    step .v (step .u coefficient) (u,v,w) =
      (jet 1 0 0 u v w + jet 0 1 0 u v w +
        w / (u*v) * (extra 0 0 0 w u v + (1-w) * jet 1 0 0 w u v)) / 4 := by
  obtain ⟨ha, hb, hc⟩ := jet_rotate h
  rw [step_vu_raw h, pairRaw, extra_zero h.w_pos h.w_lt h.u_pos h.v_pos, phi_rotate h,
      ← ha, ← hb, ← hc, neg_mul, ← transport h]
  have hu := h.u_pos
  have hv := h.v_pos
  field_simp
  ring

private theorem pairRaw_w (h : Reg u v w) :
    HasDerivAt (fun z => pairRaw u v z)
      (-(jet 1 1 0 u v w + jet 1 0 1 u v w + jet 0 1 1 u v w)) w := by
  have hp := phi_curve (U := fun _ => u) (V := fun _ => v) (W := fun z => z)
    h (hasDerivAt_const w u) (hasDerivAt_const w v) (hasDerivAt_id' w)
  have hj := jet_hasDerivAt 0 1 0 (u := fun _ => u) (v := fun _ => v) (w := fun z => z)
    h.u_pos h.u_lt h.v_pos h.w_pos (hasDerivAt_const w u) (hasDerivAt_const w v)
    (hasDerivAt_id' w)
  have hl := ((log_w h.v_pos h.w_pos).const_mul (-slopeL u)).div_const v
  have ht := ((hasDerivAt_id' w).const_sub (1+u-v)).fun_mul hj
  refine (((hl.fun_add hp).fun_add ht).div_const u).congr_deriv ?_
  have hu := h.u_pos
  have hv := h.v_pos
  have hw := h.w_pos
  norm_num
  have hc := cross_flux h
  field_simp at hc ⊢
  linarith only [hc]

/-- Equation (8). No derivatives of the factor `1-w` in (7) are required. -/
theorem step_wvu (h : Reg u v w) :
    step .w (step .v (step .u coefficient)) (u,v,w) =
      (jet 1 1 0 u v w + jet 1 0 1 u v w + jet 0 1 1 u v w) / 4 := by
  have hd := ((pairRaw_w h).div_const 4).congr_of_eventuallyEq
    (f₁ := fun z => step .v (step .u coefficient) (u,v,z))
    (h.eventually_w.mono fun _ hz => step_vu_raw hz)
  change -deriv (fun z => step .v (step .u coefficient) (u,v,z)) w = _
  rw [hd.deriv]
  ring

end ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop
