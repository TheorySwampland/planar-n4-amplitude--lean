/-
Adapted from Google DeepMind's formal-papers, The Formal Papers Authors,
PaperLib/Analysis/SpecialFunctions/FermiDiracMoments.lean at 6fbdced1be1cb1154052f19f5ca64052e32dc819.
Licensed under Apache 2.0. See vendor/moment/LICENSE and vendor/moment/ORIGIN.

Changes for Atlas 38: specialize to the first moment, use Mathlib's Basel sum,
derive integrability from nonvanishing, and omit the other moments and imports
outside Mathlib. The namespace is local to this proof.
-/
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The first Fermi–Dirac moment used in formula (4) of the direct proof. -/

namespace ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.Fermi

open Real MeasureTheory Set

/-- PaperLib's Laplace integral for natural powers. -/
private lemma laplace (m : ℕ) {a : ℝ} (ha : 0 < a) :
    ∫ t in Ioi (0 : ℝ), t ^ m * Real.exp (-a * t) = (m.factorial : ℝ) / a ^ (m + 1) := by
  have he := integral_rpow_mul_exp_neg_mul_Ioi (a := (m : ℝ) + 1) (by positivity) ha
  rw [add_sub_cancel_right, Gamma_nat_eq_factorial, one_div, inv_rpow ha.le,
    show a ^ ((m : ℝ) + 1) = a ^ (m + 1) by exact_mod_cast rpow_natCast a (m + 1)] at he
  have hcongr : ∫ t in Ioi (0 : ℝ), t ^ m * Real.exp (-a * t) =
      ∫ t in Ioi (0 : ℝ), t ^ (m : ℝ) * Real.exp (-(a * t)) :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [rpow_natCast, neg_mul]
  rw [hcongr, he, div_eq_inv_mul]

/-- Nonvanishing of the computed integral implies integrability. -/
theorem laplace_integrable (m : ℕ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ t ^ m * Real.exp (-a * t)) (Ioi 0) := by
  by_contra h
  have he := laplace m ha
  rw [integral_undef h] at he
  exact (ne_of_lt (by positivity)) he

/-- Specialization of PaperLib's Bose–Einstein moment to the first power. -/
private lemma bose {c : ℝ} (hc : 0 < c) :
    ∫ t in Ioi (0 : ℝ), t / (Real.exp (c * t) - 1) = (1 / c ^ 2) * (π ^ 2 / 6) := by
  let F : ℕ → ℝ → ℝ := fun n t ↦ t * Real.exp (-(c * ((n : ℝ) + 1)) * t)
  have hF_int (n : ℕ) : IntegrableOn (F n) (Ioi 0) := by
    simpa only [pow_one] using laplace_integrable 1 (show 0 < c * ((n : ℝ) + 1) by positivity)
  have hF_val (n : ℕ) : ∫ t in Ioi (0 : ℝ), F n t =
      (1 / c ^ 2) * (1 / ((n : ℝ) + 1) ^ 2) := by
    have h := laplace 1 (show 0 < c * ((n : ℝ) + 1) by positivity)
    simpa only [pow_one, Nat.factorial_one, Nat.cast_one, mul_pow, one_div, mul_inv] using h
  have hzeta := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), div_zero,
    sub_zero, Nat.cast_add, Nat.cast_one] at hzeta
  have hnorm : Summable fun n : ℕ ↦ ∫ t in Ioi (0 : ℝ), ‖F n t‖ := by
    have heq (n : ℕ) : ∫ t in Ioi (0 : ℝ), ‖F n t‖ = ∫ t in Ioi (0 : ℝ), F n t :=
      setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦
        Real.norm_of_nonneg (mul_nonneg ht.le (Real.exp_nonneg _))
    simp_rw [heq, hF_val]
    exact hzeta.summable.mul_left _
  have htsum := MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hnorm
  have hcongr : ∫ t in Ioi (0 : ℝ), (∑' n : ℕ, F n t) =
      ∫ t in Ioi (0 : ℝ), t / (Real.exp (c * t) - 1) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have hlt1 : Real.exp (-(c * t)) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hc ht))
    have hg := (hasSum_geometric_of_lt_one (Real.exp_nonneg _) hlt1).mul_left
      (t * Real.exp (-(c * t)))
    have hne : Real.exp (c * t) - 1 ≠ 0 :=
      sub_ne_zero.mpr (one_lt_exp_iff.mpr (mul_pos hc ht)).ne'
    rw [show t * Real.exp (-(c * t)) * (1 - Real.exp (-(c * t)))⁻¹ =
        t / (Real.exp (c * t) - 1) by
          rw [Real.exp_neg]; field_simp [hne, (Real.exp_pos (c * t)).ne']] at hg
    exact (hg.congr_fun fun n ↦ by
      dsimp only [F]; rw [← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add]; congr 2; ring).tsum_eq
  rw [← hcongr, ← htsum.tsum_eq]
  simp_rw [hF_val, tsum_mul_left, hzeta.tsum_eq]

private lemma bose_integrable {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ ↦ t / (Real.exp (c * t) - 1)) (Ioi 0) := by
  by_contra h
  have he := bose hc
  rw [integral_undef h] at he
  exact (ne_of_lt (by positivity)) he

/-- Specialization of PaperLib's Fermi–Dirac identity to unit scale and first power. -/
theorem first_moment :
    ∫ t in Ioi (0 : ℝ), t / (Real.exp t + 1) = π ^ 2 / 12 := by
  have hcongr : ∫ t in Ioi (0 : ℝ), t / (Real.exp t + 1) =
      ∫ t in Ioi (0 : ℝ), (t / (Real.exp (1 * t) - 1) -
          2 * (t / (Real.exp (2 * t) - 1))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have hgt1 : 1 < Real.exp t := one_lt_exp_iff.mpr ht
    have hsub : Real.exp t - 1 ≠ 0 := by linarith
    have hadd : Real.exp t + 1 ≠ 0 := by positivity
    have h2 : Real.exp (2 * t) - 1 = (Real.exp t - 1) * (Real.exp t + 1) := by
      rw [two_mul, Real.exp_add]
      ring
    rw [h2, one_mul]
    field_simp [hsub, hadd]
    ring
  rw [hcongr, integral_sub (bose_integrable one_pos) ((bose_integrable two_pos).const_mul 2),
    integral_const_mul, bose one_pos, bose two_pos]
  ring

end ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.Fermi
