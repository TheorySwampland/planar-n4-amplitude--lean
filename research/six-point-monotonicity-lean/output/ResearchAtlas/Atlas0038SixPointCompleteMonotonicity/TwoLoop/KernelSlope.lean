import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.KernelDef
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Uniform control of the derivatives of the logarithmic divided difference

For `0 < x < 1`, the successive signed derivatives `Sₙ = (-1)ⁿ L⁽ⁿ⁾` are nonnegative.
Differentiating `(x-1) L(x) = log x` gives
`(1-x) Sₙ₊₁ + (n+1) Sₙ = n! / x^(n+1)`. After substituting `x = uab`,
the powers of `ab` from differentiation cancel those in the upper bound.
-/

noncomputable section

namespace ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.Kernel

open Set Real Filter
open scoped Topology

def slopeCoef (i : ℕ) (s : ℝ) : ℝ := (-1 : ℝ)^i * iteratedDeriv i slopeL s

@[simp] theorem slopeCoef_zero (s : ℝ) : slopeCoef 0 s = slopeL s := by
  simp [slopeCoef]

theorem slopeCoef_nonneg (i : ℕ) {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    0 ≤ slopeCoef i s :=
  signed_log_slope i hs hs1

theorem slopeCoef_deriv (i : ℕ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (slopeCoef i) (-slopeCoef (i+1) s) s := by
  have ha : AnalyticAt ℝ (iteratedDeriv i slopeL) s := by
    induction i with
    | zero =>
      rw [iteratedDeriv_zero]
      exact (analyticAt_log hs).dslope 1
    | succ i ih => rw [iteratedDeriv_succ]; exact ih.deriv
  refine (ha.differentiableAt.hasDerivAt.const_mul ((-1 : ℝ)^i)).congr_deriv ?_
  rw [slopeCoef, iteratedDeriv_succ, pow_succ]
  ring

theorem slopeCoef_recurrence (n : ℕ) {s : ℝ} (hs : 0 < s) :
    (1 - s) * slopeCoef (n+1) s + (n+1 : ℝ) * slopeCoef n s =
      (n.factorial : ℝ) / s^(n+1) := by
  induction n generalizing s with
  | zero =>
    have h := ((hasDerivAt_id' s).sub_const 1).fun_mul (slopeCoef_deriv 0 hs)
    have he : (fun x => (x-1) * slopeCoef 0 x) = log := by
      funext x
      simpa [slopeL] using sub_smul_dslope log 1 x
    rw [he] at h
    have hk := h.unique (Real.hasDerivAt_log hs.ne')
    norm_num at hk ⊢
    linarith
  | succ n ih =>
    have h := (((hasDerivAt_id' s).const_sub 1).fun_mul (slopeCoef_deriv (n+1) hs)).fun_add
      ((slopeCoef_deriv n hs).const_mul (n+1 : ℝ))
    have he := h.congr_of_eventuallyEq
      (f₁ := fun x => (n.factorial : ℝ) / x^(n+1)) (by
        filter_upwards [Ioi_mem_nhds hs] with x hx
        exact (ih hx).symm)
    have hd := (hasDerivAt_const s (n.factorial : ℝ)).fun_div
      ((hasDerivAt_id' s).fun_pow (n+1)) (pow_ne_zero _ hs.ne')
    have hk := he.unique hd
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Nat.factorial_succ, Nat.cast_mul] at hk ⊢
    rw [pow_succ] at hk
    rw [pow_succ, pow_succ]
    field_simp at hk ⊢
    linarith only [hk]

theorem arg_lt {u a b : ℝ} (hu : 0 < u) (ha : a ∈ Ioo (0 : ℝ) 1)
    (hb : b ∈ Ioo (0 : ℝ) 1) : u*a*b < u :=
  (mul_lt_of_lt_one_right (mul_pos hu ha.1) hb.2).trans (mul_lt_of_lt_one_right hu ha.2)

/-- On `d ≤ u ≤ 1-d`, every positive-order derivative is uniformly bounded in `a,b`. -/
theorem scaled_coef_le (n : ℕ) {d u a b : ℝ} (hd : 0 < d) (hu : d ≤ u) (hu1 : u ≤ 1-d)
    (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) :
    slopeCoef (n+1) (u*a*b) * (a*b)^(n+1) ≤ (n.factorial : ℝ) / d^(n+1) / d := by
  have h0 := hd.trans_le hu
  have h1 := (arg_lt h0 ha hb).trans_le hu1
  have hs : 0 < u*a*b := mul_pos (mul_pos h0 ha.1) hb.1
  have hs1 : u*a*b < 1 := by linarith
  have haux : d * slopeCoef (n+1) (u*a*b) ≤ (n.factorial : ℝ) / (u*a*b)^(n+1) := by
    rw [← slopeCoef_recurrence n hs]
    exact (mul_le_mul_of_nonneg_right (by linarith) (slopeCoef_nonneg _ hs hs1)).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) (slopeCoef_nonneg _ hs hs1)))
  apply (le_div_iff₀ hd).mpr
  have hab : 0 < a*b := mul_pos ha.1 hb.1
  calc
    _ = d * slopeCoef (n+1) (u*a*b) * (a*b)^(n+1) := by ring
    _ ≤ (n.factorial : ℝ) / (u*a*b)^(n+1) * (a*b)^(n+1) :=
      mul_le_mul_of_nonneg_right haux (pow_nonneg hab.le _)
    _ = (n.factorial : ℝ) / u^(n+1) := by
      rw [mul_assoc u, mul_pow]
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (pow_pos hd _) (pow_le_pow_left₀ hd.le hu _)

end ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.Kernel
