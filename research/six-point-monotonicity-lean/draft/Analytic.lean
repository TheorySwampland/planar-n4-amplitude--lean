/-
Unchecked manuscript appendix, outside the Lake library.
The current resource allocation defers this stronger regularity check.
The two challenge solutions and their audits do not import this file.
-/
import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.Solution
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Real analyticity of the Atlas primitive

At each real point below 1 construct a holomorphic germ matching the
given real function. A local complex primitive exists on a disk and is
normalized at the center. The real derivative and this normalization
determine its restriction. At zero one must take the divided difference
of the preceding germ, including its derivative at the center.
-/

namespace ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.Draft

open Set Filter Metric
open scoped Topology ContDiff

private def LocalExtension (f : ℝ → ℝ) (x : ℝ) : Prop :=
  ∃ F : ℂ → ℂ, AnalyticAt ℂ F (x:ℂ) ∧ ∀ᶠ y : ℝ in 𝓝 x, F y = (f y : ℂ)

private theorem extend_primitive {f : ℝ → ℝ} {F : ℂ → ℂ} {x : ℝ}
    (ha : AnalyticAt ℂ F (x:ℂ))
    (hd : ∀ᶠ y : ℝ in 𝓝 x, HasDerivAt (fun t : ℝ => (f t : ℂ)) (F y) y) :
    LocalExtension f x := by
  obtain ⟨r, hr, hF⟩ := ha.exists_ball_analyticOnNhd
  obtain ⟨G, h₀, hG⟩ := hF.differentiableOn.isExactOn_ball.with_val_at (x:ℂ) (f x : ℂ)
  have hg : DifferentiableOn ℂ G (ball (x:ℂ) r) :=
    fun z hz => (hG z hz).differentiableAt.differentiableWithinAt
  refine ⟨G, hg.analyticAt (ball_mem_nhds _ hr), ?_⟩
  have hG' : ∀ᶠ y : ℝ in 𝓝 x, HasDerivAt (fun t : ℝ => G t) (F y) y := by
    filter_upwards [Complex.continuous_ofReal.continuousAt (ball_mem_nhds (x:ℂ) hr)]
      with y hy
    exact (hG y hy).comp_ofReal
  obtain ⟨δ, hδ, hs⟩ := Metric.mem_nhds_iff.mp (hG'.and hd)
  have he := isOpen_ball.eqOn_of_deriv_eq (convex_ball x δ).isPreconnected
    (f := fun t : ℝ => G t) (g := fun t : ℝ => (f t : ℂ))
    (fun _ ht => (hs ht).1.differentiableAt.differentiableWithinAt)
    (fun _ ht => (hs ht).2.differentiableAt.differentiableWithinAt)
    (fun _ ht => (hs ht).1.deriv.trans (hs ht).2.deriv.symm) (mem_ball_self hδ) h₀
  exact (eventually_mem_set.mpr (ball_mem_nhds x hδ)).mono fun _ ht => he ht

private theorem extend_next (n : ℕ) {x : ℝ} (hx : x < 1)
    (h : LocalExtension (polylog (n+1)) x) : LocalExtension (polylog (n+2)) x := by
  obtain ⟨F, ha, he⟩ := h
  by_cases h0 : x = 0
  · subst x
    have hF0 : F 0 = 0 := by simpa [polylog_zero] using he.self_of_nhds
    have hF' : deriv F 0 = 1 := by
      have h₁ := ha.differentiableAt.hasDerivAt.comp_ofReal
      have h₂ := h₁.congr_of_eventuallyEq (f₁ := fun y : ℝ => (polylog (n+1) y : ℂ)) he.symm
      simpa using h₂.unique (polylog_hasDerivAt_zero n).ofReal_comp
    refine extend_primitive (ha.dslope 0) ?_
    filter_upwards [he, Iio_mem_nhds (zero_lt_one : (0:ℝ) < 1)] with y hy hy1
    by_cases hy0 : y = 0
    · subst y
      simpa only [Complex.ofReal_zero, dslope_same, hF', Complex.ofReal_one] using
        (polylog_hasDerivAt_zero (n+1)).ofReal_comp
    · rw [dslope_of_ne _ (Complex.ofReal_ne_zero.mpr hy0), slope_def_field, hF0, hy,
        sub_zero, sub_zero, ← Complex.ofReal_div]
      exact (polylog_hasDerivAt n hy1 hy0).ofReal_comp
  · refine extend_primitive (F := fun z => F z / z)
      (ha.div analyticAt_id (Complex.ofReal_ne_zero.mpr h0)) ?_
    filter_upwards [he, Iio_mem_nhds hx, isOpen_ne.mem_nhds h0] with y hy hy1 hy0
    rw [hy, ← Complex.ofReal_div]
    exact (polylog_hasDerivAt n hy1 hy0).ofReal_comp

private theorem polylog_extension (n : ℕ) {x : ℝ} (hx : x < 1) :
    LocalExtension (polylog (n+1)) x := by
  induction n with
  | zero =>
    have h : 1 - (x : ℂ) ∈ Complex.slitPlane := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_mem_slitPlane]
      exact sub_pos.mpr hx
    have hlin : AnalyticAt ℂ (fun z : ℂ => 1-z) (x:ℂ) := analyticAt_const.sub analyticAt_id
    refine ⟨fun z => -Complex.log (1-z),
      (hlin.clog h).neg, ?_⟩
    filter_upwards [Iio_mem_nhds hx] with y hy
    rw [zero_add, polylog, Complex.ofReal_neg, Complex.ofReal_log (sub_pos.mpr hy).le,
      Complex.ofReal_sub, Complex.ofReal_one]
  | succ n ih => exact extend_next n hx ih

/-- All weights on the full real branch, including the base point. -/
theorem polylog_analyticAt (n : ℕ) {x : ℝ} (hx : x < 1) : AnalyticAt ℝ (polylog n) x := by
  cases n with
  | zero =>
    rw [show polylog 0 = (fun t => t / (1-t)) from by funext t; rw [polylog]]
    have hlin : AnalyticAt ℝ (fun t : ℝ => 1-t) x := analyticAt_const.sub analyticAt_id
    exact analyticAt_id.div hlin (sub_pos.mpr hx).ne'
  | succ n =>
    obtain ⟨F, ha, he⟩ := polylog_extension n hx
    apply ha.re_ofReal.congr
    filter_upwards [he] with y hy
    rw [hy, Complex.ofReal_re]

theorem yTerm_omega {x : ℝ} (hx : 0 < x) : ContDiffAt ℝ ω yTerm x := by
  have h : ContDiffAt ℝ ω (polylog 2) (1-x) :=
    (polylog_analyticAt 2 (by linarith : 1-x < 1)).contDiffAt
  exact (h.comp x (contDiffAt_const.sub contDiffAt_id)).add
    (((contDiffAt_id.log hx.ne').pow 2).div_const 2)


open Real
section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E}
  {x y m t : E → ℝ}

private theorem analytic_polylog_neg (n : ℕ)
    (hx : ContDiffAt ℝ ω x p) (hx0 : x p < 0) :
    ContDiffAt ℝ ω (fun q => polylog n (x q)) p :=
  (polylog_analyticAt n (hx0.trans zero_lt_one)).contDiffAt.comp p hx

private theorem analytic_ell_neg (n : ℕ)
    (hx : ContDiffAt ℝ ω x p) (hx0 : x p < 0) :
    ContDiffAt ℝ ω (fun q => ell n (x q)) p := by
  have hi : ContDiffAt ℝ ω (fun q => (x q)⁻¹) p := hx.inv hx0.ne
  have hn : (x p)⁻¹ < 0 := inv_lt_zero.mpr hx0
  exact ((analytic_polylog_neg n hx hx0).sub
    (contDiffAt_const.mul (analytic_polylog_neg n hi hn))).div_const 2

private theorem analytic_lFour_neg (hx : ContDiffAt ℝ ω x p) (hy : ContDiffAt ℝ ω y p)
    (hx0 : x p < 0) (hy0 : y p < 0) :
    ContDiffAt ℝ ω (fun q => lFour (x q) (y q)) p := by
  have hr := (hx.mul hy).log (mul_ne_zero hx0.ne hy0.ne)
  have hp := fun n => (analytic_ell_neg n hx hx0).add (analytic_ell_neg n hy hy0)
  exact (((((hr.pow 4).div_const 384).add (hp 4)).sub
    ((hr.div_const 2).mul (hp 3))).add
    (((hr.pow 2).div_const 8).mul (hp 2))).sub
    (((hr.pow 3).div_const 48).mul (hp 1))

private theorem analytic_mass (hm : ContDiffAt ℝ ω m p) (ht : ContDiffAt ℝ ω t p) :
    ContDiffAt ℝ ω (fun q => mass (m q) (t q)) p :=
  analytic_lFour_neg (hm.sub ht).exp.neg (hm.add ht).exp.neg
    (neg_lt_zero.mpr (exp_pos _)) (neg_lt_zero.mpr (exp_pos _))

private theorem analytic_rootTerm (hx : ContDiffAt ℝ ω x p)
    (hm : ContDiffAt ℝ ω m p) (ht : ContDiffAt ℝ ω t p)
    (hx0 : 0 < x p) (hx1 : x p < 1) :
    ContDiffAt ℝ ω (fun q => rootTerm (x q) (m q) (t q)) p := by
  have harg : 1 - (x p)⁻¹ < 0 := sub_neg.mpr ((one_lt_inv₀ hx0).mpr hx1)
  have hli := analytic_polylog_neg 4 (contDiffAt_const.sub (hx.inv hx0.ne')) harg
  exact ((analytic_mass hm ht).sub (hli.div_const 2)).add
    (contDiffAt_const.mul ((yTerm_omega hx0).comp p hx))

end Smooth

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E}
  {x y z : E → ℝ}

private theorem comp_rho (hx : ContDiffAt ℝ ω x p) (hy : ContDiffAt ℝ ω y p)
    (hz : ContDiffAt ℝ ω z p) (h : Reg (x p) (y p) (z p)) :
    ContDiffAt ℝ ω (fun q => rho (x q) (y q) (z q)) p :=
  ((hx.mul hy).mul hz).sqrt (mul_ne_zero (mul_ne_zero h.u_pos.ne' h.v_pos.ne') h.w_pos.ne')

private theorem comp_mu (hx : ContDiffAt ℝ ω x p) (hy : ContDiffAt ℝ ω y p)
    (hz : ContDiffAt ℝ ω z p) (h : Reg (x p) (y p) (z p)) :
    ContDiffAt ℝ ω (fun q => mu (x q) (y q) (z q)) p :=
  (hx.div (comp_rho hx hy hz h) h.rho_pos.ne').log (div_pos h.u_pos h.rho_pos).ne'

private theorem comp_t (hx : ContDiffAt ℝ ω x p) (hy : ContDiffAt ℝ ω y p)
    (hz : ContDiffAt ℝ ω z p) (h : Reg (x p) (y p) (z p)) :
    ContDiffAt ℝ ω (fun q => arcosh (chi (x q) (y q) (z q))) p := by
  have hc : ContDiffAt ℝ ω (fun q => chi (x q) (y q) (z q)) p :=
    (((contDiffAt_const.sub hx).sub hy).sub hz).div
      (contDiffAt_const.mul (comp_rho hx hy hz h)) (mul_ne_zero two_ne_zero h.rho_pos.ne')
  exact ContDiffAt.comp (g := arcosh) (f := fun q => chi (x q) (y q) (z q))
    p (contDiffAt_arcosh h.chi_gt) hc

end Smooth

private theorem coefficient_omega : ContDiffOn ℝ ω coefficient positiveRegion := by
  apply ContDiffOn.congr (f := fun p : ℝ × ℝ × ℝ =>
    let t := arcosh (chi p.1 p.2.1 p.2.2)
    rootTerm p.1 (mu p.1 p.2.1 p.2.2) t + rootTerm p.2.1 (mu p.2.1 p.2.2 p.1) t +
      rootTerm p.2.2 (mu p.2.2 p.1 p.2.1) t + t ^ 4 / 24 +
      Real.pi ^ 2 * t ^ 2 / 12 + Real.pi ^ 4 / 72)
  · intro p hp
    have h : Reg p.1 p.2.1 p.2.2 := hp
    have hu : ContDiffAt ℝ ω (fun q : ℝ × ℝ × ℝ => q.1) p := contDiffAt_fst
    have hv : ContDiffAt ℝ ω (fun q : ℝ × ℝ × ℝ => q.2.1) p := contDiffAt_snd.fst
    have hw : ContDiffAt ℝ ω (fun q : ℝ × ℝ × ℝ => q.2.2) p := contDiffAt_snd.snd
    have ht := comp_t hu hv hw h
    have fu := analytic_rootTerm hu (comp_mu hu hv hw h) ht h.u_pos h.u_lt
    have fv := analytic_rootTerm hv (comp_mu hv hw hu h.cycle) ht h.v_pos h.v_lt
    have fw := analytic_rootTerm hw (comp_mu hw hu hv h.cycle.cycle) ht h.w_pos h.w_lt
    exact (((((fu.add fv).add fw).add ((ht.pow 4).div_const 24)).add
      ((contDiffAt_const.mul (ht.pow 2)).div_const 12)).add contDiffAt_const).contDiffWithinAt
  · rintro ⟨u,v,w⟩ h
    exact coefficient_eq h

/-- Real analyticity on the original open region, including coincident coordinates. -/
theorem coefficient_analytic : AnalyticOnNhd ℝ coefficient positiveRegion :=
  fun _ hp => (coefficient_omega.contDiffAt (isOpen_positiveRegion.mem_nhds hp)).analyticAt

/-- The strict statement of Theorem 1 in the direct manuscript. -/
theorem two_loop_strict :
    AnalyticOnNhd ℝ coefficient positiveRegion ∧
    ∀ p ∈ positiveRegion, Real.pi ^ 4 / 72 < coefficient p ∧
      ∀ i j k : ℕ, 0 < i+j+k →
        0 < (-1 : ℝ) ^ (i+j+k) * mixedPartial i j k coefficient p := by
  refine ⟨coefficient_analytic, ?_⟩
  rintro ⟨u,v,w⟩ hp
  exact ⟨coefficient_gt (show Reg u v w from hp), fun i j k hn => strict_mixed i j k hn _ hp⟩

#check two_loop_strict
#print axioms DifferentiableOn.isExactOn_ball
#print axioms polylog_analyticAt
#print axioms coefficient_analytic
#print axioms two_loop_strict

end ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.Draft
