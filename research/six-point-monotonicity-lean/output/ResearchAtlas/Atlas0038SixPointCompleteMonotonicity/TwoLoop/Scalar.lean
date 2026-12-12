import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.ScalarBase
import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.ScalarSlope

/-! # The one-variable term of the gradient

Let gₙ(x) = Liₙ(1 − 1/x). Then g₁ is log and gₙ₊₁' is the divided
difference of gₙ at 1 divided by x. This gives a real-variable proof
of all signs in (6), including negative polylogarithm arguments below −1.
-/

noncomputable section

namespace ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop

open Set Filter Real
open scoped ContDiff Topology

variable {f g : ℝ → ℝ} {x : ℝ}

private def SignedAt (f : ℝ → ℝ) (x : ℝ) : Prop :=
  ContDiffAt ℝ ∞ f x ∧ ∀ n : ℕ, 0 ≤ (-1 : ℝ)^n * iteratedDeriv n f x

private lemma SignedAt.add (hf : SignedAt f x) (hg : SignedAt g x) :
    SignedAt (fun y => f y + g y) x := by
  refine ⟨hf.1.add hg.1, fun n => ?_⟩
  rw [iteratedDeriv_fun_add (hf.1.of_le (by simp)) (hg.1.of_le (by simp)), mul_add]
  exact add_nonneg (hf.2 n) (hg.2 n)

private lemma SignedAt.mul (hf : SignedAt f x) (hg : SignedAt g x) :
    SignedAt (fun y => f y * g y) x :=
  ⟨hf.1.mul hg.1, fun n =>
    signed_mul n (hf.1.of_le (by simp)) (hg.1.of_le (by simp)) hf.2 hg.2⟩

private lemma SignedAt.congr (hf : SignedAt f x) (he : g =ᶠ[𝓝 x] f) : SignedAt g x := by
  refine ⟨hf.1.congr_of_eventuallyEq he, fun n => ?_⟩
  rw [he.iteratedDeriv_eq n]
  exact hf.2 n

private lemma signedAt_const {a : ℝ} (ha : 0 ≤ a) : SignedAt (fun _ => a) x := by
  refine ⟨contDiffAt_const, fun n => ?_⟩
  cases n <;> simp [ha, iteratedDeriv_const]

private lemma signedAt_inv (hx : 0 < x) : SignedAt Inv.inv x :=
  ⟨contDiffAt_id.fun_inv hx.ne', fun n => signed_inv n hx⟩

private lemma signedAt_logSlope (hx : 0 < x) (hx1 : x < 1) :
    SignedAt (dslope Real.log 1) x :=
  ⟨((analyticAt_log hx).dslope 1).contDiffAt, fun n => signed_log_slope n hx hx1⟩

private lemma signedAt_neg_log (hx : 0 < x) (hx1 : x < 1) :
    SignedAt (fun y => -Real.log y) x := by
  refine ⟨(analyticAt_log hx).contDiffAt.neg, fun n => ?_⟩
  cases n with
  | zero => simpa using (neg_nonneg.mpr (Real.log_neg hx hx1).le)
  | succ n =>
    rw [iteratedDeriv_fun_neg, iteratedDeriv_succ', Real.deriv_log', pow_succ,
      mul_neg_one, neg_mul_neg]
    exact signed_inv n hx

private def branch (n : ℕ) (x : ℝ) : ℝ := polylog n (1 - x⁻¹)

private lemma branch_smooth (n : ℕ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    ContDiffAt ℝ ∞ (branch n) x := by
  have h : 1 - x⁻¹ < 0 := sub_neg.mpr ((one_lt_inv₀ hx.1).mpr hx.2)
  exact (polylog_contDiffAt n (h.trans zero_lt_one) h.ne).comp x
    (contDiffAt_const.sub (contDiffAt_id.fun_inv hx.1.ne'))

private lemma branch_continuous (n : ℕ) : ContinuousAt (branch (n+1)) 1 := by
  have hd := polylog_differentiable n (x := 1 - (1 : ℝ)⁻¹) (by norm_num)
  have hc : ContinuousAt (fun t : ℝ => 1 - t⁻¹) 1 := by fun_prop (disch := norm_num)
  exact ContinuousAt.comp (f := fun t : ℝ => 1 - t⁻¹) (x := 1)
    (g := polylog (n+1)) hd.continuousAt hc

private lemma branch_deriv (n : ℕ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (branch (n+2)) (x⁻¹ * dslope (branch (n+1)) 1 x) x := by
  have h : 1 - x⁻¹ < 0 := sub_neg.mpr ((one_lt_inv₀ hx.1).mpr hx.2)
  have hder := (polylog_hasDerivAt n (h.trans zero_lt_one) h.ne).comp x
    (((hasDerivAt_id' x).fun_inv hx.1.ne').const_sub 1)
  refine hder.congr_deriv ?_
  have h0 := hx.1
  have h1 := sub_ne_zero.mpr hx.2.ne
  rw [dslope_of_ne _ hx.2.ne, slope_def_field, branch, branch, inv_one, sub_self,
    polylog_zero, sub_zero, show 1 - x⁻¹ = (x - 1)/x by field_simp]
  field_simp

private lemma signedAt_branchSlope (n : ℕ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    SignedAt (dslope (branch (n+1)) 1) x := by
  induction n generalizing x with
  | zero =>
    have h : branch 1 = Real.log := by
      funext y
      rw [branch, polylog, sub_sub_cancel, Real.log_inv, neg_neg]
    rw [zero_add, h]
    exact signedAt_logSlope hx.1 hx.2
  | succ n ih =>
    refine ⟨dslope_smooth hx.2 (branch_smooth (n+2) hx), fun j =>
      signed_dslope_endpoint j hx (fun _ ht => branch_smooth (n+2) ht)
        (branch_continuous (n+1)) ?_⟩
    intro t ht
    have he : deriv (branch (n+2)) =ᶠ[𝓝 t] fun y => y⁻¹ * dslope (branch (n+1)) 1 y := by
      filter_upwards [isOpen_Ioo.eventually_mem ht] with y hy
      exact (branch_deriv n hy).deriv
    rw [iteratedDeriv_succ', he.iteratedDeriv_eq j]
    exact ((signedAt_inv ht.1).mul (ih ht)).2 j

private lemma scalar_signedAt (hx : x ∈ Ioo (0 : ℝ) 1) (v w : ℝ) :
    SignedAt (fun y => scalarTerm y v w) x := by
  have hlog := signedAt_neg_log hx.1 hx.2
  have hpoly := ((hlog.mul hlog).mul (signedAt_const (a := (6 : ℝ)⁻¹) (by positivity))).add
    (signedAt_const (a := log (v/w) ^ 2 / 2 + Real.pi ^ 2 / 3) (by positivity))
  have h := (signedAt_inv hx.1).mul (((signedAt_logSlope hx.1 hx.2).mul hpoly).add
    ((signedAt_const (a := 2) (by norm_num)).mul (signedAt_branchSlope 2 hx)))
  refine h.congr ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
  have ht0 := ht.1
  have ht1 := sub_ne_zero.mpr ht.2.ne
  have ht1' := sub_ne_zero.mpr ht.2.ne'
  simp only [scalarTerm, dslope_of_ne _ ht.2.ne, slope_def_field, branch,
    Real.log_one, sub_zero, inv_one, sub_self, polylog_zero]
  field_simp
  ring

/-- The term independent of the hexagon in −4 Eᵤ has alternating derivatives of every order. -/
theorem signed_scalarTerm (n : ℕ) {u : ℝ} (hu : 0 < u) (hu1 : u < 1) (v w : ℝ) :
    0 ≤ (-1 : ℝ)^n * iteratedDeriv n (fun x => scalarTerm x v w) u :=
  (scalar_signedAt ⟨hu, hu1⟩ v w).2 n

theorem scalarTerm_contDiffAt {u : ℝ} (hu : 0 < u) (hu1 : u < 1) (v w : ℝ) :
    ContDiffAt ℝ ∞ (fun x => scalarTerm x v w) u :=
  (scalar_signedAt ⟨hu, hu1⟩ v w).1

end ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop
