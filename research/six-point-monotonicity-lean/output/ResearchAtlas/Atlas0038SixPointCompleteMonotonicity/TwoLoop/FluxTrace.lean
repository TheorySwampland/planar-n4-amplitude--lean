import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.FluxBound
import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.Rectangle
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Boundary traces after subtracting the two corner fields

The product of the normal coordinate with the logarithm extends through
the lower side. On the upper side the two components in (3) have opposite
traces, while both components in (8) vanish.
-/

noncomputable section
namespace ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop

open Set Real MeasureTheory Filter
open scoped Topology

variable {a b u v w : ℝ}

private theorem edge_den_pos (hv : 0 < v) (hv1 : v < 1) (hw : 0 < w)
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) :
    0 < denom v w a b ∧ 0 < corner v w a b := by
  have hx := sub_nonneg.mpr ha.2
  have hy := sub_pos.mpr hb.2
  have hv' := sub_pos.mpr hv1
  have hb' := hb.1
  rw [show denom v w a b = v*(1-b) + (1-v)*(1-a)*(1-b) + w*b*(1-a) by
    unfold denom; ring, corner]
  constructor <;> positivity

private theorem edge_diff (hu : 0 < u) (hv : 0 < v) (hv1 : v < 1) (hw : 0 < w)
    (p : ℝ × ℝ) (hp : p ∈ box) :
    DifferentiableAt ℝ (fun p : ℝ × ℝ => edgeA u v w p.1 p.2) p ∧
    DifferentiableAt ℝ (fun p : ℝ × ℝ => edgeB u v w p.1 p.2) p := by
  obtain ⟨hn, hd⟩ := edge_den_pos hv hv1 hw (Ioo_subset_Icc_self hp.1) hp.2
  have hl : DifferentiableAt ℝ (fun p : ℝ × ℝ => slopeL (u*p.1*p.2)) p := by
    have h : 0 < u*p.1*p.2 := mul_pos (mul_pos hu hp.1.1) hp.2.1
    exact (((analyticAt_log h).dslope 1).differentiableAt).comp p
      (f := fun p : ℝ × ℝ => u*p.1*p.2) (by fun_prop)
  have hN : DifferentiableAt ℝ (fun p : ℝ × ℝ => denom v w p.1 p.2) p := by
    unfold denom; fun_prop
  have hD : DifferentiableAt ℝ (fun p : ℝ × ℝ => corner v w p.1 p.2) p := by
    unfold corner; fun_prop
  have hiN := hN.inv hn.ne'
  have hiD := hD.inv hd.ne'
  constructor
  · simp only [edgeA, kern, div_eq_mul_inv]
    exact ((by fun_prop : DifferentiableAt ℝ (fun p : ℝ × ℝ => v*p.1) p).mul
      (hl.mul hiN)).sub ((differentiableAt_const (v * slopeL u)).mul hiD)
  · simp only [edgeB, div_eq_mul_inv, ← inv_pow]
    exact (((by fun_prop : DifferentiableAt ℝ (fun p : ℝ × ℝ => (1-p.1)*p.1*p.2) p).mul hl).mul
      (hiN.pow 2)).sub
      ((by fun_prop : DifferentiableAt ℝ (fun p : ℝ × ℝ => (1-p.1)*slopeL u) p).mul
        (hiD.pow 2))

private theorem edge_scaled_continuous (hu : 0 < u) (hu1 : u < 1)
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) :
    ContinuousAt (fun x => x * slopeL (u*x*b)) a := by
  have hab : u*a*b < 1 :=
    ((mul_le_of_le_one_right (mul_nonneg hu.le ha.1) hb.2.le).trans
      (mul_le_of_le_one_right hu.le ha.2)).trans_lt hu1
  have harg : Continuous (fun x => u*x*b) := by fun_prop
  have hcont : ContinuousAt (fun x => (u*x*b*log (u*x*b)/(u*b)) / (u*x*b-1)) a :=
    ((continuous_mul_log.comp harg).continuousAt.div_const _).div
      (harg.continuousAt.sub continuousAt_const) (sub_ne_zero.mpr hab.ne)
  refine hcont.congr ?_
  filter_upwards [harg.continuousAt (Iio_mem_nhds hab)] with x hx
  change u*x*b < 1 at hx
  rw [slopeL, dslope_of_ne _ hx.ne, slope_def_field, log_one, sub_zero]
  have hb' := hb.1
  have hx' := sub_ne_zero.mpr hx.ne
  field_simp

private theorem edge_continuous (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hv1 : v < 1)
    (hw : 0 < w) (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) :
    ContinuousAt (fun x => edgeA u v w x b) a ∧ ContinuousAt (fun x => edgeB u v w x b) a := by
  obtain ⟨hn, hd⟩ := edge_den_pos hv hv1 hw ha hb
  have hs := edge_scaled_continuous hu hu1 ha hb
  have hN : ContinuousAt (fun x => denom v w x b) a := by unfold denom; fun_prop
  have hD : ContinuousAt (fun x => corner v w x b) a := by unfold corner; fun_prop
  constructor
  · rw [show (fun x => edgeA u v w x b) = (fun x =>
      v*(x*slopeL (u*x*b)) / denom v w x b - v*slopeL u / corner v w x b) by
        funext x; unfold edgeA kern; ring]
    exact ((continuousAt_const.mul hs).div hN hn.ne').sub
      (continuousAt_const.div hD hd.ne')
  · rw [show (fun x => edgeB u v w x b) = (fun x =>
      (1-x)*b*(x*slopeL (u*x*b)) / denom v w x b ^ 2 -
      (1-x)*slopeL u / corner v w x b ^ 2) by funext x; unfold edgeB; ring]
    exact (((by fun_prop : ContinuousAt (fun x : ℝ => (1-x)*b) a).mul hs).div
      (hN.pow 2) (pow_ne_zero _ hn.ne')).sub
      ((by fun_prop : ContinuousAt (fun x : ℝ => (1-x)*slopeL u) a).div
        (hD.pow 2) (pow_ne_zero _ hd.ne'))

theorem edgeA_data (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hv1 : v < 1)
    (hw : 0 < w) (hw1 : w < 1) :
    EdgeData (edgeA u v w) (fun b => -(v * slopeL u / (w + v*(1-b))))
      (fun b => (slopeL (u*b) - slopeL u) / (1-b)) := by
  refine ⟨fun p hp => (edge_diff hu hv hv1 hw p hp).1, ?_, ?_,
    edgeA_bound hu hu1 hv hv1 hw hw1⟩
  · intro b hb
    have h := (edge_continuous hu hu1 hv hv1 hw (left_mem_Icc.mpr zero_le_one) hb).1
    have h0 : edgeA u v w 0 b = -(v * slopeL u / (w + v*(1-b))) := by
      simp [edgeA, corner]
    rw [← h0]
    exact tendsto_nhdsWithin_of_tendsto_nhds h.tendsto
  · intro b hb
    have h := (edge_continuous hu hu1 hv hv1 hw (right_mem_Icc.mpr zero_le_one) hb).1
    have h1 : edgeA u v w 1 b = (slopeL (u*b) - slopeL u) / (1-b) := by
      simp only [edgeA, kern, corner, denom, sub_self, zero_mul, mul_zero, zero_add,
        add_zero, mul_one]
      have hy := sub_pos.mpr hb.2
      field_simp
    rw [← h1]
    exact tendsto_nhdsWithin_of_tendsto_nhds h.tendsto

theorem edgeB_data (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hv1 : v < 1)
    (hw : 0 < w) (hw1 : w < 1) :
    EdgeData (edgeB u v w) (fun b => -(slopeL u / (w + v*(1-b))^2)) (fun _ => 0) := by
  refine ⟨fun p hp => (edge_diff hu hv hv1 hw p hp).2, ?_, ?_,
    edgeB_bound hu hu1 hv hv1 hw hw1⟩
  · intro b hb
    have h := (edge_continuous hu hu1 hv hv1 hw (left_mem_Icc.mpr zero_le_one) hb).2
    have h0 : edgeB u v w 0 b = -(slopeL u / (w + v*(1-b))^2) := by
      simp [edgeB, corner]
    rw [← h0]
    exact tendsto_nhdsWithin_of_tendsto_nhds h.tendsto
  · intro b hb
    have h := (edge_continuous hu hu1 hv hv1 hw (right_mem_Icc.mpr zero_le_one) hb).2
    have h1 : edgeB u v w 1 b = 0 := by simp [edgeB]
    rw [show 𝓝 (0 : ℝ) = 𝓝 (edgeB u v w 1 b) by rw [h1]]
    exact tendsto_nhdsWithin_of_tendsto_nhds h.tendsto

end ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop
