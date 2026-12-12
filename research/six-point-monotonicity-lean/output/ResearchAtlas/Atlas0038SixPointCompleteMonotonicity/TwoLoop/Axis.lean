import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.Region

/-!
# Signed coordinate differentiation

Words of axes act from right to left. Each letter absorbs one minus sign.
All congruence lemmas below use equality on the open region, even when the
conclusion will eventually be evaluated at a single point.
-/

noncomputable section

namespace ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop

open Set Filter
open scoped Topology ContDiff

abbrev Pt := ℝ × ℝ × ℝ

inductive Axis
  | u | v | w
  deriving DecidableEq

def Axis.coord : Axis → Pt → ℝ
  | .u, p => p.1
  | .v, p => p.2.1
  | .w, p => p.2.2

def Axis.replace : Axis → Pt → ℝ → Pt
  | .u, p, x => (x, p.2.1, p.2.2)
  | .v, p, y => (p.1, y, p.2.2)
  | .w, p, z => (p.1, p.2.1, z)

@[simp] theorem Axis.replace_coord (a : Axis) (p : Pt) : a.replace p (a.coord p) = p := by
  cases a <;> rfl

theorem Axis.eventually_mem (a : Axis) {p : Pt} (h : p ∈ positiveRegion) :
    ∀ᶠ x in 𝓝 (a.coord p), a.replace p x ∈ positiveRegion := by
  obtain ⟨u, v, w⟩ := p
  change Reg u v w at h
  cases a
  · exact h.eventually_u
  · exact h.eventually_v
  · exact h.eventually_w

def step (a : Axis) (f : Pt → ℝ) (p : Pt) : ℝ :=
  -deriv (fun x => f (a.replace p x)) (a.coord p)

def steps : List Axis → (Pt → ℝ) → Pt → ℝ
  | [], f => f
  | a :: tail, f => step a (steps tail f)

def Smooth (f : Pt → ℝ) : Prop := ContDiffOn ℝ ∞ f positiveRegion

variable {f g : Pt → ℝ}

theorem step_congr (a : Axis) (h : EqOn f g positiveRegion) :
    EqOn (step a f) (step a g) positiveRegion := by
  intro p hp
  have hfg : (fun x => f (a.replace p x)) =ᶠ[𝓝 (a.coord p)] (fun x => g (a.replace p x)) :=
    (a.eventually_mem hp).mono fun _ hx => h hx
  exact congrArg Neg.neg hfg.deriv_eq

theorem steps_congr (l : List Axis) (h : EqOn f g positiveRegion) :
    EqOn (steps l f) (steps l g) positiveRegion := by
  induction l with
  | nil => exact h
  | cons a l ih => exact step_congr a ih

theorem steps_append (l r : List Axis) (f : Pt → ℝ) :
    steps (l ++ r) f = steps l (steps r f) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.cons_append, steps, steps, ih]

end ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop
