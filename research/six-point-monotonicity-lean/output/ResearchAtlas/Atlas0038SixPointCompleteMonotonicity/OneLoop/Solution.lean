import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.OneLoop.Definition
import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.ScalarBase
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! # The one-loop baseline

The negative derivative of the normalization is a reciprocal times the
divided difference of log. The mixed derivatives in distinct variables
vanish because the normalization is a sum of one-variable functions.
-/

noncomputable section

namespace ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.OneLoop

open Set Filter
open scoped ContDiff Topology

theorem yTerm_pos {x : ℝ} (hx : 0 < x) (hx1 : x < 1) : 0 < yTerm x := by
  rw [TwoLoop.yTerm_eq_neg_polylog hx hx1]
  exact neg_pos.mpr (TwoLoop.polylog_neg 1 (sub_neg.mpr ((one_lt_inv₀ hx).mpr hx1)))

theorem signed_yTerm (n : ℕ) {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    0 ≤ (-1 : ℝ)^n * iteratedDeriv n yTerm x := by
  cases n with
  | zero => simpa using (yTerm_pos hx hx1).le
  | succ n =>
    have he : deriv yTerm =ᶠ[𝓝 x] fun y => -(y⁻¹ * dslope Real.log 1 y) := by
      filter_upwards [Ioo_mem_nhds hx hx1] with y hy
      have hy0 := hy.1
      have hy1 := sub_ne_zero.mpr hy.2.ne
      have hy1' := sub_ne_zero.mpr hy.2.ne'
      rw [(TwoLoop.yTerm_hasDerivAt hy.1 hy.2).deriv, dslope_of_ne _ hy.2.ne,
        slope_def_field, Real.log_one, sub_zero]
      field_simp
      ring
    rw [iteratedDeriv_succ', he.iteratedDeriv_eq n, iteratedDeriv_fun_neg, pow_succ,
      mul_neg_one, neg_mul_neg]
    exact signed_mul n (f := Inv.inv) (g := dslope Real.log 1)
      (contDiffAt_id.fun_inv hx.ne') (((analyticAt_log hx).dslope 1).contDiffAt)
      (fun i => signed_inv i hx) (fun i => signed_log_slope i hx hx1)

private lemma iterated_yTerm_add (n : ℕ) (a b x : ℝ) :
    iteratedDeriv (n+1) (fun y => yTerm y + a + b) x =
      iteratedDeriv (n+1) yTerm x := by
  rw [show (fun y => yTerm y + a + b) = (fun y => (a+b) + yTerm y) by
    funext y; ring]
  exact iteratedDeriv_const_add (Nat.succ_pos n) _

private lemma signed_normalization (i j k : ℕ) {u v w : ℝ}
    (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hv1 : v < 1) (hw : 0 < w) (hw1 : w < 1) :
    0 ≤ (-1 : ℝ)^(i+j+k) * mixedPartial i j k normalizationY (u,v,w) := by
  cases k with
  | succ k =>
    simp only [mixedPartial, normalizationY, iteratedDeriv_const_add (Nat.succ_pos k)]
    cases j with
    | succ j => simp [iteratedDeriv_const]
    | zero =>
      cases i with
      | succ i => simp [iteratedDeriv_const]
      | zero => simpa using signed_yTerm (k+1) hw hw1
  | zero =>
    simp only [mixedPartial, normalizationY, iteratedDeriv_zero, add_zero]
    cases j with
    | succ j =>
      have he (x : ℝ) : iteratedDeriv (j+1) (fun y => yTerm x + yTerm y + yTerm w) v =
          iteratedDeriv (j+1) yTerm v := by
        simp_rw [add_comm (yTerm x)]
        exact iterated_yTerm_add j _ _ _
      simp_rw [he]
      cases i with
      | succ i => simp [iteratedDeriv_const]
      | zero => simpa using signed_yTerm (j+1) hv hv1
    | zero =>
      simp only [iteratedDeriv_zero, add_zero]
      cases i with
      | succ i =>
        rw [iterated_yTerm_add]
        exact signed_yTerm (i+1) hu hu1
      | zero =>
        simp only [iteratedDeriv_zero, pow_zero, one_mul]
        exact (add_pos (add_pos (yTerm_pos hu hu1) (yTerm_pos hv hv1))
          (yTerm_pos hw hw1)).le

/-- Henn–Raman, arXiv:2407.05755v3 §4, eqs. (28)–(30), in the one-loop
normalization and corrected positive region of Atlas problem 38. -/
theorem one_loop_complete_monotonicity : IsCompletelyMonotoneAtLoop 1 coefficient := by
  constructor
  · rintro ⟨u,v,w⟩ ⟨hu,hv,hw,hs,_⟩
    have h₁ : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ => yTerm p.1) (u,v,w) :=
      (yTerm_contDiffAt hu (by linarith)).fst' (y := (v,w))
    have h₂ : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ => yTerm p.2.1) (u,v,w) :=
      ((yTerm_contDiffAt hv (by linarith)).fst' (y := w)).snd' (x := u)
    have h₃ : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ => yTerm p.2.2) (u,v,w) :=
      ((yTerm_contDiffAt hw (by linarith)).snd' (x := v)).snd' (x := u)
    exact ((((h₁.add h₂).add h₃).neg).div_const 2).contDiffWithinAt
  · rintro i j k ⟨u,v,w⟩ ⟨hu,hv,hw,hs,_⟩
    have h := signed_normalization i j k hu (by linarith) hv (by linarith) hw (by linarith)
    have he : mixedPartial i j k coefficient (u,v,w) =
        -mixedPartial i j k normalizationY (u,v,w) / 2 := by
      simp only [mixedPartial, coefficient, iteratedDeriv_div_const, iteratedDeriv_fun_neg]
    rw [he, show 1+i+j+k = (i+j+k)+1 by omega, pow_succ]
    convert div_nonneg h (by norm_num : (0:ℝ) ≤ 2) using 1
    ring

end ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.OneLoop
