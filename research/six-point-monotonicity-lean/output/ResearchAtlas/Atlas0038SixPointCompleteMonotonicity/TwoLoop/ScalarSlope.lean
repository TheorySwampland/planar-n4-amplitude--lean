import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.Basic
import Mathlib.Analysis.Calculus.Taylor

/-! # Divided differences with an endpoint of lower regularity

Here only continuity of the primitive at 1 is needed. Taylor's theorem is
applied on [x,y] with y < 1. The polynomial is evaluated at 1 by taking
the limit in y. Its remainder is a positive multiple of the derivative of
the divided difference, at any fixed order.
-/

noncomputable section

namespace ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop

open Set Filter
open scoped ContDiff Topology

variable {f : ℝ → ℝ} {x : ℝ}

private theorem derivIter (hf : ContDiffAt ℝ ∞ f x) (n : ℕ) :
    HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n+1) f x) x := by
  have h : ContDiffAt ℝ ∞ (iteratedDeriv n f) x := by
    induction n with
    | zero => simpa
    | succ n ih => rw [iteratedDeriv_succ]; exact ih.derivWithin (by simp)
  rw [iteratedDeriv_succ]
  exact (h.differentiableAt (by simp)).hasDerivAt

theorem dslope_smooth (hx : x < 1) (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (dslope f 1) x := by
  refine ((hf.sub (contDiffAt_const (c := f 1))).div (contDiffAt_id.sub contDiffAt_const)
    (sub_ne_zero.mpr hx.ne)).congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hx] with t ht
  rw [dslope_of_ne _ (ne_of_lt ht), slope_def_field]
  rfl

private theorem dslope_step (n : ℕ) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hf : ∀ t ∈ Ioo (0 : ℝ) 1, ContDiffAt ℝ ∞ f t) :
    (x-1) * iteratedDeriv (n+1) (dslope f 1) x +
      (n+1 : ℝ) * iteratedDeriv n (dslope f 1) x = iteratedDeriv (n+1) f x := by
  have hd := dslope_smooth hx.2 (hf x hx)
  induction n generalizing x with
  | zero =>
    have H := ((hasDerivAt_id' x).sub_const 1).fun_mul
      (hd.differentiableAt (by simp)).hasDerivAt
    have he : (fun t => (t-1) * dslope f 1 t) = (fun t => f t - f 1) := by
      funext t
      exact sub_smul_dslope f 1 t
    rw [he] at H
    simpa [add_comm] using H.unique (((hf x hx).differentiableAt
      (by simp)).hasDerivAt.sub_const (f 1))
  | succ n ih =>
    have H := (((hasDerivAt_id' x).sub_const 1).fun_mul (derivIter hd (n+1))).fun_add
      ((derivIter hd n).const_mul (n+1 : ℝ))
    have H' := H.congr_of_eventuallyEq (f₁ := iteratedDeriv (n+1) f) (by
      filter_upwards [isOpen_Ioo.eventually_mem hx] with y hy
      exact (ih hy (dslope_smooth hy.2 (hf y hy))).symm)
    push_cast
    convert H'.unique (derivIter (hf x hx) (n+1)) using 1
    ring

private theorem dslope_remainder (n : ℕ) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hf : ∀ t ∈ Ioo (0 : ℝ) 1, ContDiffAt ℝ ∞ f t) :
    f 1 - taylorWithinEval f n univ x 1 =
      (1-x)^(n+1) / n.factorial * iteratedDeriv n (dslope f 1) x := by
  induction n with
  | zero =>
    rw [taylor_within_zero_eval, iteratedDeriv_zero, dslope_of_ne _ hx.2.ne, slope_def_field]
    have hne := sub_ne_zero.mpr hx.2.ne
    norm_num
    field_simp
    ring
  | succ n ih =>
    rw [taylorWithinEval_succ, ← sub_sub, ih, iteratedDerivWithin_univ, smul_eq_mul,
      ← dslope_step n hx hf, Nat.factorial_succ]
    have hfct : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    push_cast
    field_simp
    ring

/-- Alternating derivatives of a divided difference. The primitive only
needs to be continuous at the right endpoint. -/
theorem signed_dslope_endpoint (n : ℕ) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hf : ∀ t ∈ Ioo (0 : ℝ) 1, ContDiffAt ℝ ∞ f t)
    (hc : ContinuousAt f 1)
    (hs : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ (-1 : ℝ)^n * iteratedDeriv (n+1) f t) :
    0 ≤ (-1 : ℝ)^n * iteratedDeriv n (dslope f 1) x := by
  have hpoly : ContinuousAt (taylorWithinEval f n univ x) 1 := by
    change ContinuousAt (fun y => taylorWithinEval f n univ x y) 1
    simp_rw [taylor_within_apply]
    fun_prop
  have hrem : 0 ≤ (-1 : ℝ)^n * (f 1 - taylorWithinEval f n univ x 1) := by
    refine ge_of_tendsto ((continuousAt_const.mul (hc.sub hpoly)).continuousWithinAt
      (s := Iio (1 : ℝ))).tendsto ?_
    filter_upwards [Ioo_mem_nhdsLT hx.2] with y hy
    have hd : ContDiffOn ℝ (n+1) f (uIcc x y) := by
      rw [uIcc_of_le hy.1.le]
      intro t ht
      exact ((hf t ⟨hx.1.trans_le ht.1, ht.2.trans_lt hy.2⟩).of_le
        (by simp)).contDiffWithinAt
    obtain ⟨z, hz, he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := n) hy.1.ne hd
    rw [uIoo_of_le hy.1.le] at hz
    have ht : taylorWithinEval f n univ x y = taylorWithinEval f n (uIcc x y) x y := by
      rw [taylor_within_apply, taylor_within_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [iteratedDerivWithin_univ, iteratedDerivWithin_eq_iteratedDeriv
        (uniqueDiffOn_uIcc hy.1.ne) ((hf x hx).of_le (by simp)) left_mem_uIcc]
    change 0 ≤ (-1 : ℝ)^n * (f y - taylorWithinEval f n univ x y)
    rw [ht, he, ← mul_div_assoc, ← mul_assoc]
    exact div_nonneg (mul_nonneg (hs z ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩)
      (pow_nonneg (sub_nonneg.mpr hy.1.le) _)) (Nat.cast_nonneg _)
  rw [dslope_remainder n hx hf, mul_left_comm] at hrem
  exact nonneg_of_mul_nonneg_right hrem (div_pos (pow_pos (sub_pos.mpr hx.2) _)
    (by exact_mod_cast Nat.factorial_pos n))

end ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop
