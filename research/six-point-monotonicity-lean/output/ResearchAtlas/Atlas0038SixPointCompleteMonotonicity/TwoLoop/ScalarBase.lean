import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.Basic

/-! # The negative real branch and the cancellation in the normalization

The recursive integral fixes the value at zero. We only use the quotient
form of the differential recursion off zero.
-/

noncomputable section

namespace ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop

open Set Filter Real
open scoped ContDiff Topology

/-- The sign on the entire negative ray, without a power series radius restriction. -/
theorem polylog_neg (n : ℕ) {x : ℝ} (hx : x < 0) : polylog (n+1) x < 0 := by
  induction n generalizing x with
  | zero =>
    rw [zero_add, polylog]
    exact neg_neg_of_pos (Real.log_pos (by linarith))
  | succ n ih =>
    have hcont : ContinuousOn (polylog (n+2)) (Icc x 0) :=
      fun _ ht => (polylog_differentiable (n+1)
        (lt_of_le_of_lt ht.2 zero_lt_one)).continuousAt.continuousWithinAt
    obtain ⟨t, ht, ht'⟩ := exists_hasDerivAt_eq_slope (polylog (n+2))
      (fun y => polylog (n+1) y / y) hx hcont (fun _ hy =>
        polylog_hasDerivAt n (hy.2.trans zero_lt_one) hy.2.ne)
    have hpos := div_pos_of_neg_of_neg (ih ht.2) ht.2
    rw [ht', polylog_zero, zero_sub] at hpos
    exact neg_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hx)).mp hpos)

/-- Derivative on the open interval. At the endpoint 1 a removable
singularity has to be filled before using this expression. -/
theorem yTerm_hasDerivAt {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    HasDerivAt yTerm (Real.log x / (x * (1-x))) x := by
  have h1 := (polylog_hasDerivAt 0 (show 1-x < 1 by linarith)
    (sub_pos.mpr hx1).ne').comp x ((hasDerivAt_id' x).const_sub 1)
  refine (h1.fun_add (((Real.hasDerivAt_log hx.ne').fun_pow 2).div_const 2)).congr_deriv ?_
  rw [Nat.zero_add, polylog, sub_sub_cancel]
  field_simp
  ring

/-
The next proof adapts Bastiaan J Braams's Real.dilog_add_dilog_div_sub_one
in DLMF/Polylog/Dilog.lean (bjbraams/lean-DLMF, 6f0bc49410a9759d879c784235b5f5af2c80f52a).
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under the Apache License 2.0, see vendor/dlmf/LICENSE.

Changes: use the Atlas integral and its differentiability instead of
DLMF.Polylog.Real.dilog. The terms involving the derivative at zero cancel
without evaluating it. No special value or power-series lemma is needed.
-/
/-- Landen's identity on the real branch (DLMF 25.12.3). -/
theorem polylog_two_add_div_sub_one {x : ℝ} (hx : x < 1) :
    polylog 2 x + polylog 2 (x / (x - 1)) = -(Real.log (1 - x) ^ 2 / 2) := by
  set L : ℝ → ℝ := fun x => polylog 2 x + polylog 2 (x / (x - 1)) + Real.log (1 - x) ^ 2 / 2
  have hd (y : ℝ) (hy : y ∈ Iio (1 : ℝ)) : HasDerivAt L 0 y := by
    have hy1 : y < 1 := hy
    have hy1' : y - 1 ≠ 0 := by linarith
    have hq : HasDerivAt (fun y : ℝ => y / (y - 1)) (-1 / (y - 1) ^ 2) y := by
      have := (hasDerivAt_id y).div ((hasDerivAt_id y).sub_const 1) hy1'
      refine this.congr_deriv ?_
      simp only [id]; field_simp; ring
    have hlt : y / (y - 1) < 1 := by
      rw [div_lt_one_of_neg (by linarith)]; linarith
    have h1 := (polylog_differentiable 1 hy1).hasDerivAt
    have h2 := (polylog_differentiable 1 hlt).hasDerivAt.comp y hq
    have h3 := ((((hasDerivAt_id y).const_sub 1).log (show 1 - id y ≠ 0 by simp; linarith)).pow
      2).div_const 2
    have h := (h1.add h2).add h3
    refine h.congr_deriv ?_
    by_cases h0 : y = 0
    · subst h0; simp
    · have hq0 : y / (y - 1) ≠ 0 := div_ne_zero h0 hy1'
      have h1y : 1 - y ≠ 0 := by linarith
      rw [(polylog_hasDerivAt 0 hy1 h0).deriv, (polylog_hasDerivAt 0 hlt hq0).deriv,
        zero_add, polylog, polylog,
        show 1 - y / (y - 1) = (1 - y)⁻¹ by field_simp; ring, Real.log_inv]
      simp only [id]
      field_simp
      ring
  have hc := isOpen_Iio.is_const_of_deriv_eq_zero (convex_Iio (1 : ℝ)).isPreconnected
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t ht).deriv) (show x ∈ Iio (1 : ℝ) from hx)
    (show (0 : ℝ) ∈ Iio (1 : ℝ) by norm_num)
  simp only [L, zero_div, polylog_zero, sub_zero, Real.log_one] at hc
  norm_num at hc
  linarith

/-- In the GSVV coefficient the dilogarithm sum is minus the normalization. -/
theorem yTerm_eq_neg_polylog {x : ℝ} (hx : 0 < x) (_hx1 : x < 1) :
    yTerm x = -polylog 2 (1 - x⁻¹) := by
  have h := polylog_two_add_div_sub_one (x := 1-x) (by linarith)
  rw [sub_sub_cancel, show 1-x-1 = -x by ring,
    show (1-x) / -x = 1-x⁻¹ by field_simp; ring] at h
  unfold yTerm
  linarith

end ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop
