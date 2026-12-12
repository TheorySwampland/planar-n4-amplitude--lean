/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0. See vendor/commute/ORIGIN for both licenses and inputs.

Adapted from PaperLib's ContDiffAt.iterDirectionalDeriv_perm and
TauCeti.fderiv_fderiv_apply_comm. This version uses the Atlas coordinate
restriction and its sign, with smoothness assumed only on the open region.
-/
import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.Axis
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Reordering the signed coordinate derivatives

A coordinate derivative at a point in the region is evaluation of the Fréchet
derivative on a fixed negative unit vector. Thus a step preserves smoothness
on the region. Schwarz symmetry gives adjacent swaps and any permutation follows.
-/

noncomputable section

namespace ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop

open Set Filter
open scoped ContDiff Topology

variable {f : Pt → ℝ} {p : Pt}

private def Axis.vec (a : Axis) : Pt := a.replace 0 1

private theorem Axis.replace_hasDerivAt (a : Axis) (p : Pt) (x : ℝ) :
    HasDerivAt (a.replace p) a.vec x := by
  cases a
  · exact (hasDerivAt_id' x).prodMk (hasDerivAt_const x p.2)
  · exact (hasDerivAt_const x p.1).prodMk
      ((hasDerivAt_id' x).prodMk (hasDerivAt_const x p.2.2))
  · exact (hasDerivAt_const x p.1).prodMk
      ((hasDerivAt_const x p.2.1).prodMk (hasDerivAt_id' x))

private theorem step_eq_direction (h : Smooth f) (a : Axis) (hp : p ∈ positiveRegion) :
    step a f p = fderiv ℝ f p (-a.vec) := by
  have hd := (ContDiffOn.contDiffAt h (isOpen_positiveRegion.mem_nhds hp)).differentiableAt
    (by simp)
  rw [step, map_neg]
  exact congrArg Neg.neg (hd.hasFDerivAt.comp_hasDerivAt_of_eq (a.coord p)
    (a.replace_hasDerivAt p _) (a.replace_coord p).symm).deriv

theorem Smooth.step (h : Smooth f) (a : Axis) : Smooth (step a f) := by
  have hf := ((contDiffOn_infty_iff_fderiv_of_isOpen isOpen_positiveRegion).mp h).2
  exact (hf.clm_apply (contDiffOn_const (c := -a.vec))).congr
    (fun _ hp => step_eq_direction h a hp)

theorem Smooth.steps (h : Smooth f) (l : List Axis) : Smooth (steps l f) := by
  induction l with
  | nil => exact h
  | cons a l ih => exact ih.step a

private theorem second_direction (h : Smooth f) (a b : Axis) (hp : p ∈ positiveRegion) :
    step a (step b f) p = fderiv ℝ (fderiv ℝ f) p (-a.vec) (-b.vec) := by
  have he : step b f =ᶠ[𝓝 p] (fun q => fderiv ℝ f q (-b.vec)) := by
    filter_upwards [isOpen_positiveRegion.mem_nhds hp] with q hq
    exact step_eq_direction h b hq
  have hd : DifferentiableAt ℝ (fderiv ℝ f) p :=
    ((ContDiffOn.contDiffAt h (isOpen_positiveRegion.mem_nhds hp)).fderiv_right
      (m := 1) (by simp)).differentiableAt one_ne_zero
  rw [step_eq_direction (h.step b) a hp, he.fderiv_eq]
  have hv := ((ContinuousLinearMap.apply ℝ ℝ (-b.vec)).hasFDerivAt.comp p
    hd.hasFDerivAt).fderiv
  exact congrArg (fun A : Pt →L[ℝ] ℝ => A (-a.vec)) hv

theorem step_comm (h : Smooth f) (a b : Axis) :
    EqOn (step a (step b f)) (step b (step a f)) positiveRegion := by
  intro p hp
  rw [second_direction h a b hp, second_direction h b a hp]
  exact (ContDiffOn.contDiffAt h (isOpen_positiveRegion.mem_nhds hp)).isSymmSndFDerivAt
    (by simp) _ _

/-- Preserve the identity on the whole region so later steps can differentiate it. -/
theorem steps_perm {as bs : List Axis} {f : Pt → ℝ} (h : Smooth f) (hp : List.Perm as bs) :
    EqOn (steps as f) (steps bs f) positiveRegion := by
  induction hp with
  | nil => exact eqOn_refl _ _
  | cons a _ ih => exact step_congr a ih
  | swap a b l => exact step_comm (h.steps l) b a
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop
