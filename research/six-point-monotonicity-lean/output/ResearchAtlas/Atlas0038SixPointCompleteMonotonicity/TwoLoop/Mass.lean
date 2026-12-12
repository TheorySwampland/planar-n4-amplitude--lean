import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.MassBasic

/-!
# The sign and differential of one GSVV summand

This file proves the one-variable part of (1) and the differential at the
start of §4 of the direct proof. Taking symmetric and antisymmetric parts
of the polylogarithms gives an elementary primitive for the coefficient
of the root parameter. Only a one-dimensional fundamental theorem of
calculus is needed to identify that primitive with the finite moment.
-/

noncomputable section

namespace ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop

open Real Set

private def H (n : ℕ) (b : ℝ) : ℝ := ell n (-exp b)

private def pairSum (n : ℕ) (m t : ℝ) : ℝ := H n (m - t) + H n (m + t)

private def pairDiff (n : ℕ) (m t : ℝ) : ℝ := H n (m + t) - H n (m - t)

private lemma li_exp_deriv (n : ℕ) (b : ℝ) :
    HasDerivAt (fun y => polylog (n + 2) (-exp y)) (polylog (n + 1) (-exp b)) b := by
  have hp : -exp b < 0 := neg_neg_of_pos (exp_pos b)
  exact ((polylog_hasDerivAt n (hp.trans zero_lt_one) hp.ne).comp b
    (hasDerivAt_exp b).fun_neg).congr_deriv (div_mul_cancel₀ _ hp.ne)

private lemma H_deriv (n : ℕ) (b : ℝ) :
    HasDerivAt (H (n + 2)) (H (n + 1) b) b := by
  have he (k : ℕ) : H k = fun x =>
      (polylog k (-exp x) - (-1 : ℝ)^k * polylog k (-exp (-x))) / 2 := by
    funext x
    simp only [H, ell, inv_neg, exp_neg]
  rw [he, he]
  have hn := (li_exp_deriv n (-b)).comp b (hasDerivAt_id' b).fun_neg
  refine (((li_exp_deriv n b).fun_sub
    (hn.const_mul ((-1 : ℝ) ^ (n + 2)))).div_const 2).congr_deriv ?_
  rw [pow_succ _ (n+1)]
  ring

private lemma pairSum_deriv {m t : ℝ → ℝ} {x dm dt : ℝ}
    (hm : HasDerivAt m dm x) (ht : HasDerivAt t dt x) (n : ℕ) :
    HasDerivAt (fun y => pairSum (n+2) (m y) (t y))
      (pairSum (n+1) (m x) (t x) * dm + pairDiff (n+1) (m x) (t x) * dt) x := by
  refine (((H_deriv n _).comp x (hm.fun_sub ht)).fun_add
    ((H_deriv n _).comp x (hm.fun_add ht))).congr_deriv ?_
  simp only [pairSum, pairDiff]
  ring

private lemma pairDiff_deriv (m t : ℝ) (n : ℕ) :
    HasDerivAt (fun y => pairDiff (n+2) y t) (pairDiff (n+1) m t) m := by
  refine (((H_deriv n _).comp m ((hasDerivAt_id' m).add_const t)).fun_sub
    ((H_deriv n _).comp m ((hasDerivAt_id' m).sub_const t))).congr_deriv ?_
  simp only [pairDiff, mul_one]

private lemma blog_split (m t : ℝ) :
    blog m t = log (1 + exp (m - t)) + log (1 + exp (m + t)) := by
  rw [blog, ← log_mul (by positivity) (by positivity)]
  congr 1
  rw [cosh_eq, exp_sub, exp_add, exp_neg, two_mul m, exp_add]
  field_simp
  ring

private lemma pairSum_one (m t : ℝ) : pairSum 1 m t = m - blog m t := by
  rw [pairSum, H, H, ell_one_neg_exp, ell_one_neg_exp, blog_split]
  ring

private lemma mass_eq (m t : ℝ) :
    mass m t = -(m^4 / 8) + pairSum 4 m t - m * pairSum 3 m t +
      m^2 / 2 * pairSum 2 m t + m^3 / 6 * blog m t := by
  have he : log (-exp (m - t) * -exp (m + t)) = 2*m := by
    rw [neg_mul_neg, ← exp_add, log_exp]
    ring
  simp only [mass, lFour, he]
  change _ + pairSum 4 m t - _ * pairSum 3 m t + _ * pairSum 2 m t -
    _ * pairSum 1 m t = _
  rw [pairSum_one]
  ring

theorem mass_zero (t : ℝ) : mass 0 t = 0 := by
  simp [mass_eq, pairSum, H, ell, exp_neg, inv_neg]
  ring

/-- Coefficient of `dt` in `dM - m³ dB / 6`. -/
private def residue (m t : ℝ) : ℝ :=
  pairDiff 3 m t - m * pairDiff 2 m t + m^2 / 2 * pairDiff 1 m t

private lemma mass_deriv_raw {m t : ℝ → ℝ} {x dm dt db : ℝ}
    (hm : HasDerivAt m dm x) (ht : HasDerivAt t dt x)
    (hb : HasDerivAt (fun y => blog (m y) (t y)) db x) :
    HasDerivAt (fun y => mass (m y) (t y))
      ((m x)^3 / 6 * db + residue (m x) (t x) * dt) x := by
  simp only [mass_eq]
  have h₁ := (((hm.fun_pow 4).div_const 8).fun_neg.fun_add
    (pairSum_deriv hm ht 2)).fun_sub (hm.fun_mul (pairSum_deriv hm ht 1))
  have h₂ := h₁.fun_add (((hm.fun_pow 2).div_const 2).fun_mul (pairSum_deriv hm ht 0))
  refine (h₂.fun_add (((hm.fun_pow 3).div_const 6).fun_mul hb)).congr_deriv ?_
  norm_num [residue, pairSum_one]
  ring

private lemma pairDiff_one_deriv (m t : ℝ) :
    HasDerivAt (fun y => pairDiff 1 y t) (-sinh t / (cosh t + cosh m)) m := by
  have he : (fun y => pairDiff 1 y t) = (fun y =>
      t - log (1 + exp (y+t)) + log (1 + exp (y-t))) := by
    funext y
    rw [pairDiff, H, H, ell_one_neg_exp, ell_one_neg_exp]
    ring
  rw [he]
  have hp := ((((hasDerivAt_id' m).add_const t).exp).const_add 1).log (by positivity)
  have hn := ((((hasDerivAt_id' m).sub_const t).exp).const_add 1).log (by positivity)
  refine ((hp.const_sub t).fun_add hn).congr_deriv ?_
  simp only [cosh_eq, sinh_eq, exp_sub, exp_add, exp_neg, mul_one]
  field_simp
  ring

private lemma residue_deriv (m t : ℝ) :
    HasDerivAt (fun y => residue y t)
      (-(sinh t / 2) * (m^2 / (cosh t + cosh m))) m := by
  have hi := hasDerivAt_id' m
  have h := (pairDiff_deriv m t 1).fun_sub (hi.fun_mul (pairDiff_deriv m t 0))
  refine (h.fun_add (((hi.fun_pow 2).div_const 2).fun_mul
    (pairDiff_one_deriv m t))).congr_deriv ?_
  norm_num
  ring

private lemma residue_eq (m t : ℝ) :
    residue m t = -(sinh t / 2) * moment m (cosh t) := by
  have hz : residue 0 t = 0 := by
    simp [residue, pairDiff, H, ell, exp_neg, inv_neg]
    ring
  have hc : Continuous (fun x => -(sinh t / 2) * (x^2 / (cosh t + cosh x))) :=
    continuous_const.mul ((continuous_id.pow 2).div (continuous_const.add continuous_cosh)
      (fun x => (add_pos (cosh_pos t) (cosh_pos x)).ne'))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => residue_deriv x t) (hc.intervalIntegrable 0 m)
  rw [hz, sub_zero, intervalIntegral.integral_const_mul] at h
  exact h.symm

/-- The complete differential of one GSVV summand along an arbitrary real curve.
The extra derivatives describe the composed elementary functions B and C. -/
theorem mass_hasDerivAt {m t : ℝ → ℝ} {x dm dt db dc : ℝ}
    (hm : HasDerivAt m dm x) (ht : HasDerivAt t dt x)
    (hb : HasDerivAt (fun y => blog (m y) (t y)) db x)
    (hc : HasDerivAt (fun y => cosh (t y)) dc x) :
    HasDerivAt (fun y => mass (m y) (t y))
      ((m x)^3 / 6 * db - moment (m x) (cosh (t x)) / 2 * dc) x := by
  refine (mass_deriv_raw hm ht hb).congr_deriv ?_
  rw [residue_eq, hc.unique ht.cosh]
  ring

/-- First partial derivative of B written as a sum of positive ratios. -/
def blogSlope (m t : ℝ) : ℝ :=
  exp (m - t) / (1 + exp (m - t)) + exp (m + t) / (1 + exp (m + t))

theorem blogSlope_pos (m t : ℝ) : 0 < blogSlope m t := by
  unfold blogSlope
  positivity

theorem blog_hasDerivAt_left (m t : ℝ) :
    HasDerivAt (fun y => blog y t) (blogSlope m t) m := by
  simp only [blog_split]
  have hn := ((((hasDerivAt_id' m).sub_const t).exp).const_add 1).log (by positivity)
  have hp := ((((hasDerivAt_id' m).add_const t).exp).const_add 1).log (by positivity)
  simpa only [mul_one, blogSlope] using hn.fun_add hp

theorem mass_hasDerivAt_left (m t : ℝ) :
    HasDerivAt (fun y => mass y t) (m^3 / 6 * blogSlope m t) m := by
  simpa only [mul_zero, add_zero] using mass_deriv_raw (hasDerivAt_id' m)
    (hasDerivAt_const m t) (blog_hasDerivAt_left m t)

/-- Formula (1) for the one-slot term, with the orientation valid also at m < 0. -/
theorem mass_integral (m t : ℝ) :
    mass m t = ∫ s in (0 : ℝ)..m, s^3 / 6 * blogSlope s t := by
  have hc : Continuous (fun s => s^3 / 6 * blogSlope s t) := by
    unfold blogSlope
    fun_prop (disch := intros; positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => mass y t)
    (fun s _ => mass_hasDerivAt_left s t) (hc.intervalIntegrable 0 m),
    mass_zero, sub_zero]

theorem mass_nonneg (m t : ℝ) : 0 ≤ mass m t := by
  rw [mass_integral]
  rcases le_total 0 m with h | h
  · exact intervalIntegral.integral_nonneg h (fun s hs =>
      mul_nonneg (div_nonneg (pow_nonneg hs.1 3) (by norm_num)) (blogSlope_pos s t).le)
  · rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_nonneg h fun s hs => neg_nonneg.mpr ?_
    exact mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (by
        rw [show s^3 = s^2 * s by ring]
        exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg s) hs.2) (by norm_num))
      (blogSlope_pos s t).le

end ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop
