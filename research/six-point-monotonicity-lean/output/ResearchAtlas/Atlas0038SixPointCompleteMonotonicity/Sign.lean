module

public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Signs of iterated derivatives

The logarithmic divided difference at 1 has alternating derivatives.
The proof differentiates the defining identity of a divided difference
and applies the mean value theorem to a weighted derivative.
-/

public section

namespace ResearchAtlas.Atlas0038SixPointCompleteMonotonicity

open Set Filter
open scoped ContDiff Topology

theorem signed_inv (n : ℕ) {x : ℝ} (hx : 0 < x) :
    0 ≤ (-1 : ℝ)^n * iteratedDeriv n Inv.inv x := by
  rw [iteratedDeriv_eq_iterate, iter_deriv_inv, ← mul_assoc, ← mul_assoc, ← mul_pow]
  norm_num
  positivity

theorem signed_mul {f g : ℝ → ℝ} {x : ℝ} (n : ℕ)
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x)
    (hf' : ∀ i, 0 ≤ (-1 : ℝ)^i * iteratedDeriv i f x)
    (hg' : ∀ i, 0 ≤ (-1 : ℝ)^i * iteratedDeriv i g x) :
    0 ≤ (-1 : ℝ)^n * iteratedDeriv n (fun t => f t * g t) x := by
  rw [iteratedDeriv_fun_mul hf hg, Finset.mul_sum]
  refine Finset.sum_nonneg fun i hi => ?_
  have h : (-1 : ℝ)^n = (-1 : ℝ)^i * (-1 : ℝ)^(n-i) := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
  rw [h]
  convert mul_nonneg (Nat.cast_nonneg (α := ℝ) (n.choose i))
    (mul_nonneg (hf' i) (hg' (n-i))) using 1
  ring

private theorem analytic_derivative {f : ℝ → ℝ} {x : ℝ} (h : AnalyticAt ℝ f x) (n : ℕ) :
    HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n+1) f x) x := by
  have hh : AnalyticAt ℝ (iteratedDeriv n f) x := by
    induction n with
    | zero => simpa
    | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv
  rw [iteratedDeriv_succ]
  exact hh.differentiableAt.hasDerivAt

private theorem dslope_derivative (n : ℕ) {f : ℝ → ℝ} {x a : ℝ} (hf : AnalyticAt ℝ f x) :
    (x - a) * iteratedDeriv (n+1) (dslope f a) x +
      (n+1 : ℝ) * iteratedDeriv n (dslope f a) x = iteratedDeriv (n+1) f x := by
  induction n generalizing x with
  | zero =>
    have H := ((hasDerivAt_id' x).sub_const a).fun_mul (hf.dslope a).differentiableAt.hasDerivAt
    have he : (fun t => (t-a) * dslope f a t) = (fun t => f t - f a) := by
      funext t
      exact sub_smul_dslope f a t
    rw [he] at H
    simpa [add_comm] using H.unique (hf.differentiableAt.hasDerivAt.sub_const (f a))
  | succ n ih =>
    have H := (((hasDerivAt_id' x).sub_const a).fun_mul (analytic_derivative (hf.dslope a) (n+1))).fun_add
      ((analytic_derivative (hf.dslope a) n).const_mul (n+1 : ℝ))
    have H' := H.congr_of_eventuallyEq (f₁ := iteratedDeriv (n+1) f) (by
      filter_upwards [hf.eventually_analyticAt] with t ht
      exact (ih ht).symm)
    push_cast
    convert H'.unique (analytic_derivative hf (n+1)) using 1
    ring

/-- Dividing the increment of a function by the increment of its argument
preserves the derivative signs of its derivative, to the left of the anchor. -/
theorem signed_dslope {f : ℝ → ℝ} {x a : ℝ} (hxa : x < a) (n : ℕ)
    (hf : ∀ t ∈ Icc x a, AnalyticAt ℝ f t)
    (hs : ∀ t ∈ Ioo x a, 0 ≤ (-1 : ℝ)^n * iteratedDeriv (n+1) f t) :
    0 ≤ (-1 : ℝ)^n * iteratedDeriv n (dslope f a) x := by
  let g := fun t => (a-t)^(n+1) * ((-1 : ℝ)^n * iteratedDeriv n (dslope f a) t)
  let dg := fun t => -((a-t)^n * ((-1 : ℝ)^n * iteratedDeriv (n+1) f t))
  have hd : ∀ t ∈ Icc x a, HasDerivAt g (dg t) t := by
    intro t ht
    have hp := (((hasDerivAt_id' t).const_sub a).fun_pow (n+1)).fun_mul
      ((analytic_derivative ((hf t ht).dslope a) n).const_mul ((-1 : ℝ)^n))
    dsimp [g, dg]
    rw [← dslope_derivative n (a := a) (hf t ht)]
    convert hp using 1
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, pow_succ]
    ring
  have hg : AntitoneOn g (Icc x a) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc x a)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt) ?_
    rw [interior_Icc]
    exact fun t ht => neg_nonpos.mpr
      (mul_nonneg (pow_nonneg (sub_nonneg.mpr ht.2.le) n) (hs t ht))
  have hz := hg (left_mem_Icc.mpr hxa.le) (right_mem_Icc.mpr hxa.le) hxa.le
  have ha : g a = 0 := by simp [g]
  rw [ha] at hz
  exact nonneg_of_mul_nonneg_right hz (pow_pos (sub_pos.mpr hxa) _)

theorem signed_log_slope (n : ℕ) {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    0 ≤ (-1 : ℝ)^n * iteratedDeriv n (dslope Real.log 1) x := by
  refine signed_dslope hx1 n (fun t ht => analyticAt_log (hx.trans_le ht.1)) ?_
  intro t ht
  rw [iteratedDeriv_succ', Real.deriv_log']
  exact signed_inv n (hx.trans ht.1)

end ResearchAtlas.Atlas0038SixPointCompleteMonotonicity
