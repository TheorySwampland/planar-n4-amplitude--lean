import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.KernelBound
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Strict signs for the kernel derivatives

The signed derivatives of the logarithmic divided difference are nonnegative
on the open unit interval. At any zero, Fermat's theorem would force two
consecutive derivatives to vanish. The recurrence excludes this possibility.
-/

noncomputable section

namespace ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop

open Set Real Filter MeasureTheory
open scoped Topology

namespace Kernel

theorem slopeCoef_pos (i : ℕ) {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    0 < slopeCoef i s := by
  refine lt_of_le_of_ne (slopeCoef_nonneg i hs hs1) fun h => ?_
  have hmin : IsLocalMin (slopeCoef i) s := by
    change ∀ᶠ t in 𝓝 s, slopeCoef i s ≤ slopeCoef i t
    filter_upwards [Ioo_mem_nhds hs hs1] with t ht
    exact h.ge.trans (slopeCoef_nonneg i ht.1 ht.2)
  have hnext := neg_eq_zero.mp (hmin.hasDerivAt_eq_zero (slopeCoef_deriv i hs))
  have hr := slopeCoef_recurrence i hs
  rw [hnext, ← h, mul_zero, mul_zero, add_zero] at hr
  exact (show 0 < (i.factorial : ℝ) / s^(i+1) by positivity).ne hr

variable {u v w a b : ℝ}

theorem term_pos (r i j k : ℕ) (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hw : 0 < w)
    (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) :
    0 < jetTerm r i j k u v w a b := by
  have ha₀ := ha.1
  have hb₀ := hb.1
  have ha₁ := sub_pos.mpr ha.2
  have hb₁ := sub_pos.mpr hb.2
  have hN := denom_pos hv hw ha hb
  have hl := slopeCoef_pos i (mul_pos (mul_pos hu ha₀) hb₀) ((arg_lt hu ha hb).trans hu1)
  change 0 < (slopeCoef i (u*a*b) * (a*b)^i) * rightCoef r j k v w a b
  unfold rightCoef
  positivity

theorem integral_pos (r i j k : ℕ) (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hw : 0 < w) :
    0 < ∫ p in box, jetTerm r i j k u v w p.1 p.2 := by
  have hp : ∀ p ∈ box, 0 < jetTerm r i j k u v w p.1 p.2 :=
    fun _ h => term_pos r i j k hu hu1 hv hw h.1 h.2
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_
    (jetTerm_integrable r i j k hu hu1 hv hw)).mpr ?_
  · filter_upwards [ae_restrict_mem box_meas] with p h
    exact (hp p h).le
  · have h : (Ioo (0 : ℝ) 1).Nonempty := nonempty_Ioo.mpr zero_lt_one
    have hbox : 0 < volume box := (isOpen_Ioo.prod isOpen_Ioo).measure_pos volume (h.prod h)
    exact hbox.trans_le (measure_mono fun p h => ⟨(hp p h).ne', h⟩)

end Kernel

/-- Every signed mixed derivative of the hexagon (2) is strictly positive. -/
theorem jet_pos (i j k : ℕ) {u v w : ℝ}
    (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hw : 0 < w) :
    0 < jet i j k u v w :=
  Kernel.integral_pos 0 i j k hu hu1 hv hw

/-- Strict positivity also holds for the auxiliary kernel in (7). -/
theorem extra_pos (i j k : ℕ) {u v w : ℝ}
    (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hw : 0 < w) :
    0 < extra i j k u v w :=
  Kernel.integral_pos 1 i j k hu hu1 hv hw

end ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop
