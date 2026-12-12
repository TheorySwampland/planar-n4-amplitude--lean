import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.Partial
import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.KernelSign
import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.Scalar

/-!
# Three derivative families

For one active coordinate use (6), for two use the nonnegative combination
in (7), and for all three use (8). The support of allowed further derivatives
is part of each statement.
-/

noncomputable section

namespace ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop

private theorem scalar_weak : Weak AlongU (fun p => scalarTerm p.1 p.2.1 p.2.2) := by
  let F : ℕ → Pt → ℝ := fun n p => signedIter n (fun x => scalarTerm x p.2.1 p.2.2) p.1
  have hf : ∀ n, Weak AlongU (F n) := by
    apply Signed.of_family
    · rintro n ⟨u,v,w⟩ hp
      change Reg u v w at hp
      exact signed_scalarTerm n hp.u_pos hp.u_lt v w
    · intro n a ha
      change a = .u at ha
      subst a
      refine ⟨n+1, ?_⟩
      rintro ⟨u,v,w⟩ hp
      change Reg u v w at hp
      exact signedIter_deriv (scalarTerm_contDiffAt hp.u_pos hp.u_lt v w) n
  apply (hf 0).congr
  intro p _
  simp [F, signedIter]

theorem pure_sign : Strict AlongU (step .u coefficient) := by
  have h₀ : Weak AlongU (fun p => 1 - p.2.1 - p.2.2) := by
    apply weak_of_constant_slices
    · rintro ⟨u,v,w⟩ hp
      change Reg u v w at hp
      dsimp only
      linarith only [hp.u_pos, hp.sum_lt]
    · intro a h p x
      change a = .u at h
      subst a
      rfl
  have h₁ := (h₀.mul_nonneg (weak_inverse AlongU .u)).mul_nonneg
    (weak_on_axes phi_strict AlongU)
  have h₂ := strictly_add_weak (strict_on_axes phi_strict AlongU) h₁
  have h₃ := strictly_add_weak h₂ scalar_weak
  apply (strict_scale h₃ (c := 1/4) (by norm_num)).congr
  rintro ⟨u,v,w⟩ hp
  rw [step_u hp]
  simp only [Axis.coord]
  ring

private theorem w_weak (g : ℝ → ℝ) (hg : ∀ z : ℝ, 0 < z → z < 1 → 0 ≤ g z) :
    Weak AlongUV (fun p => g p.2.2) := by
  apply weak_of_constant_slices
  · rintro ⟨u,v,w⟩ hp
    change Reg u v w at hp
    exact hg w hp.w_pos hp.w_lt
  · intro a ha p x
    cases a
    · rfl
    · rfl
    · exact False.elim (ha rfl)

theorem pair_sign : Strict AlongUV (step .v (step .u coefficient)) := by
  have hw := w_weak (fun z => z) (fun _ hz _ => hz.le)
  have ht := w_weak (fun z => 1-z) (fun _ _ hz => sub_nonneg.mpr hz.le)
  have hc := (hw.mul_nonneg (weak_inverse AlongUV .u)).mul_nonneg (weak_inverse AlongUV .v)
  have he := weak_on_axes (extra_strict 0 0 0).rotate_axes AlongUV
  have hj := weak_on_axes (jet_strict 1 0 0).rotate_axes AlongUV
  have hb := he.add (R := (0 ≤ ·)) (ht.mul_nonneg hj) (fun _ _ => add_nonneg)
  have hs := strict_on_axes (strictly_add (jet_strict 1 0 0) (jet_strict 0 1 0)) AlongUV
  apply (strict_scale (strictly_add_weak hs (hc.mul_nonneg hb)) (c := 1/4) (by norm_num)).congr
  rintro ⟨u,v,w⟩ hp
  rw [step_vu hp]
  simp only [Axis.coord, Function.comp_apply, rotate, div_eq_mul_inv, mul_inv]
  ring

theorem triple_sign : Strict AlongAll (step .w (step .v (step .u coefficient))) := by
  have hs := strictly_add (strictly_add (jet_strict 1 1 0) (jet_strict 1 0 1)) (jet_strict 0 1 1)
  apply (strict_scale hs (c := 1/4) (by norm_num)).congr
  rintro ⟨u,v,w⟩ hp
  rw [step_wvu hp]
  ring

end ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop
