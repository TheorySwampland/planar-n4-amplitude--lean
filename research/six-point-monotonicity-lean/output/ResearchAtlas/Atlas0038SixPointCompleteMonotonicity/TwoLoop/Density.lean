import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.KernelDef
import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.FluxField
import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.Bound
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Pointwise divergence in the hexagon identities

The two fields in `FluxField` have the same divergence on the open square as
the fields in §2 and §4 of the direct proof. The identities concern sums of
derivatives. They do not assume separate integrability of the summands.
-/

noncomputable section

namespace ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop

open Set

def densityA (u v w : ℝ) (p : ℝ × ℝ) : ℝ :=
  (v-w) * (jetTerm 0 0 0 0 u v w p.1 p.2 - u * jetTerm 0 1 0 0 u v w p.1 p.2)
    + v*(1-v) * jetTerm 0 0 1 0 u v w p.1 p.2
    - w*(1-w) * jetTerm 0 0 0 1 u v w p.1 p.2

def densityB (u v w : ℝ) (p : ℝ × ℝ) : ℝ :=
  jetTerm 0 0 1 0 u v w p.1 p.2 + jetTerm 0 0 0 1 u v w p.1 p.2
    - u * (jetTerm 0 1 1 0 u v w p.1 p.2 + jetTerm 0 1 0 1 u v w p.1 p.2)
    + (1-v-w) * jetTerm 0 0 1 1 u v w p.1 p.2

variable {u v w a b : ℝ}

private theorem corner_ne (hv : 0 < v) (hw : 0 < w)
    (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1) : corner v w a b ≠ 0 :=
  (add_pos (mul_pos hw (sub_pos.mpr ha.2)) (mul_pos hv (sub_pos.mpr hb.2))).ne'

private theorem hdCorner (v w a b : ℝ) :
    HasDerivAt (fun x => corner v w x b) (-w) a := by
  simpa only [corner, mul_neg, mul_one] using (((hasDerivAt_id' a).const_sub 1).const_mul w).add_const (v*(1-b))

private theorem hdDenom (v w a b : ℝ) :
    HasDerivAt (fun x => denom v w x b) ((v-1)*(1-b)-w*b) a := by
  have h := hasDerivAt_id' a
  refine ((((h.const_sub 1).mul_const (1-b)).fun_add ((h.const_mul v).mul_const (1-b))).fun_add
    ((h.const_sub 1).const_mul (w*b))).congr_deriv ?_
  ring

private theorem hdSlope (hu : 0 < u) (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun x => slopeL (u*x*b)) (deriv slopeL (u*a*b) * (u*b)) a := by
  have hp := mul_pos (mul_pos hu ha.1) hb.1
  have hd : DifferentiableAt ℝ slopeL (u*a*b) := ((analyticAt_log hp).dslope 1).differentiableAt
  exact hd.hasDerivAt.comp a ((hasDerivAt_const_mul (x := a) u).mul_const b)

private def edgeDA (u v w a b : ℝ) : ℝ :=
  v * (slopeL (u*a*b) / denom v w a b) +
    v*a * ((deriv slopeL (u*a*b) * (u*b) * denom v w a b -
      slopeL (u*a*b) * ((v-1)*(1-b)-w*b)) / denom v w a b ^ 2)
    - v * slopeL u * w / corner v w a b ^ 2

private theorem edgeDA_correct (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun x => edgeA u v w x b) (edgeDA u v w a b) a := by
  have hk := (hdSlope hu ha hb).fun_div (hdDenom v w a b) (denom_pos hv hw ha hb).ne'
  have hc := (hasDerivAt_const a (v*slopeL u)).fun_div
    (hdCorner v w a b) (corner_ne hv hw ha hb)
  refine (((hasDerivAt_const_mul (x := a) v).fun_mul hk).fun_sub hc).congr_deriv ?_
  unfold edgeDA
  ring

private theorem denom_rev (v w a b : ℝ) : denom w v b a = denom v w a b := by
  unfold denom
  ring

private theorem corner_rev (v w a b : ℝ) : corner w v b a = corner v w a b := by
  unfold corner
  ring

set_option maxHeartbeats 600000 in
theorem densityA_divergence (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (a : ℝ) (ha : a ∈ Ioo (0:ℝ) 1) (b : ℝ) (hb : b ∈ Ioo (0:ℝ) 1) :
    ∃ d e : ℝ, HasDerivAt (fun x => edgeA u v w x b) d a ∧
      HasDerivAt (fun y => -edgeA u w v y a) e b ∧ d + e = densityA u v w (a,b) := by
  refine ⟨_, _, edgeDA_correct hu hv hw ha hb, (edgeDA_correct hu hw hv hb ha).fun_neg, ?_⟩
  simp only [densityA, edgeDA, corner_rev v w a b, denom_rev v w a b,
    show u*b*a = u*a*b by ring, jetTerm, iteratedDeriv_zero, iteratedDeriv_one]
  norm_num
  have hn := (denom_pos hv hw ha hb).ne'
  have hc := corner_ne hv hw ha hb
  field_simp
  unfold denom
  ring

private def edgeDB (u v w a b : ℝ) : ℝ :=
  ((1-2*a)*b*slopeL (u*a*b) + (1-a)*a*b*(deriv slopeL (u*a*b)*(u*b))) /
    denom v w a b ^ 2 -
    2*(1-a)*a*b*slopeL (u*a*b)*((v-1)*(1-b)-w*b) / denom v w a b ^ 3
    + (slopeL u / corner v w a b ^ 2 -
        2*(1-a)*slopeL u*w / corner v w a b ^ 3)

private theorem edgeDB_correct (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun x => edgeB u v w x b) (edgeDB u v w a b) a := by
  have hn := (denom_pos hv hw ha hb).ne'
  have hc := corner_ne hv hw ha hb
  have hp := (hasDerivAt_id' a).const_sub 1
  have hq := ((hp.fun_mul (hasDerivAt_id' a)).mul_const b).fun_mul (hdSlope hu ha hb)
  have hd := hq.fun_div ((hdDenom v w a b).fun_pow 2) (pow_ne_zero 2 hn)
  have ht := (hp.mul_const (slopeL u)).fun_div ((hdCorner v w a b).fun_pow 2)
    (pow_ne_zero 2 hc)
  refine (hd.fun_sub ht).congr_deriv ?_
  unfold edgeDB
  norm_num
  field_simp
  ring

private theorem cornerB_cancel (c a b v w : ℝ) (hc : corner v w a b ≠ 0) :
    (c / corner v w a b ^ 2 - 2*(1-a)*c*w / corner v w a b ^ 3) +
    (c / corner v w a b ^ 2 - 2*(1-b)*c*v / corner v w a b ^ 3) = 0 := by
  field_simp
  unfold corner
  ring

set_option maxHeartbeats 800000 in
theorem densityB_divergence (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (a : ℝ) (ha : a ∈ Ioo (0:ℝ) 1) (b : ℝ) (hb : b ∈ Ioo (0:ℝ) 1) :
    ∃ d e : ℝ, HasDerivAt (fun x => edgeB u v w x b) d a ∧
      HasDerivAt (fun y => edgeB u w v y a) e b ∧ d + e = densityB u v w (a,b) := by
  refine ⟨_, _, edgeDB_correct hu hv hw ha hb, edgeDB_correct hu hw hv hb ha, ?_⟩
  simp only [edgeDB, corner_rev v w a b, denom_rev v w a b, show u*b*a = u*a*b by ring]
  rw [add_add_add_comm, cornerB_cancel _ a b v w (corner_ne hv hw ha hb), add_zero]
  simp only [densityB, jetTerm, iteratedDeriv_zero, iteratedDeriv_one]
  norm_num [Nat.factorial]
  have hn := (denom_pos hv hw ha hb).ne'
  field_simp
  unfold denom
  ring

end ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop
