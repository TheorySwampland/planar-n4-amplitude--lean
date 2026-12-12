import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.Alternating
import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.Order

/-!
# Restricting and rotating families of signed derivatives

The axis restriction is essential for the term with factor `1-w` in (7).
The reciprocal of a coordinate has weak signs in all three axes.
-/

noncomputable section

namespace ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop

open Set
open scoped ContDiff

abbrev AlongU (a : Axis) : Prop := a = .u
abbrev AlongUV (a : Axis) : Prop := a ≠ .w
abbrev AlongAll (_ : Axis) : Prop := True

variable {A B : Axis → Prop} {P Q : ℝ → Prop} {f g : Pt → ℝ}

theorem Signed.restrict (hf : Signed A P f) (hB : ∀ a, B a → A a)
    (hP : ∀ x, P x → Q x) : Signed B Q f := by
  intro n
  induction n generalizing f with
  | zero => exact fun p hp => hP _ (hf 0 p hp)
  | succ n ih =>
    intro a ha
    exact ⟨hf.diff (hB a ha), ih (hf.derivative (hB a ha))⟩

theorem Signed.rotate_axes (hf : Signed A P f) :
    Signed (fun a => A a.nextAxis) P (f ∘ rotate) := by
  intro n
  induction n generalizing f with
  | zero => exact fun _ hp => hf 0 _ (rotate_mem hp)
  | succ n ih =>
    intro a ha
    constructor
    · intro p hp
      have hd := hf.diff (a := a.nextAxis) ha (rotate p) (rotate_mem hp)
      simpa only [Axis.rotate_coord, Axis.rotate_replace, Function.comp_def] using hd
    · rw [step_rotate]
      exact ih (hf.derivative ha)

theorem strictly_add_weak (hf : Strict A f) (hg : Weak A g) :
    Strict A (fun p => f p + g p) :=
  hf.add hg fun _ _ => add_pos_of_pos_of_nonneg

theorem strictly_add (hf : Strict A f) (hg : Strict A g) :
    Strict A (fun p => f p + g p) :=
  hf.add hg fun _ _ => add_pos

theorem strict_scale (hf : Strict A f) {c : ℝ} (hc : 0 < c) :
    Strict A (fun p => c * f p) :=
  hf.scale c fun _ => mul_pos hc

theorem strict_on_axes (hf : Strict AlongAll f) (A : Axis → Prop) : Strict A f :=
  hf.restrict (fun _ _ => trivial) (fun _ hx => hx)

theorem weak_on_axes (hf : Strict AlongAll f) (A : Axis → Prop) : Weak A f :=
  hf.restrict (fun _ _ => trivial) (fun _ hx => hx.le)

theorem Axis.coord_pos (a : Axis) {p : Pt} (hp : p ∈ positiveRegion) : 0 < a.coord p := by
  rcases p with ⟨u, v, w⟩
  change Reg u v w at hp
  cases a
  · exact hp.u_pos
  · exact hp.v_pos
  · exact hp.w_pos

theorem Axis.coord_self (a : Axis) (p : Pt) (x : ℝ) : a.coord (a.replace p x) = x := by
  cases a <;> rfl

theorem Axis.coord_other {a b : Axis} (h : b ≠ a) (p : Pt) (x : ℝ) :
    a.coord (b.replace p x) = a.coord p := by
  cases a <;> cases b <;> first | rfl | exact False.elim (h rfl)

/-- The signed derivatives of a smooth function of one real variable. -/
def signedIter (n : ℕ) (g : ℝ → ℝ) (x : ℝ) : ℝ := (-1 : ℝ)^n * iteratedDeriv n g x

theorem signedIter_deriv {g : ℝ → ℝ} {x : ℝ} (hg : ContDiffAt ℝ ∞ g x) (n : ℕ) :
    HasDerivAt (signedIter n g) (-signedIter (n+1) g x) x := by
  have h : ContDiffAt ℝ ∞ (iteratedDeriv n g) x := by
    induction n with
    | zero => simpa
    | succ n ih => rw [iteratedDeriv_succ]; exact ih.derivWithin (by simp)
  refine ((h.differentiableAt (by simp)).hasDerivAt.const_mul ((-1 : ℝ)^n)).congr_deriv ?_
  rw [signedIter, iteratedDeriv_succ, pow_succ]
  ring

/-- A reciprocal on any axis, with zero derivatives on all the other axes. -/
theorem weak_inverse (A : Axis → Prop) (a : Axis) :
    Weak A (fun p => (a.coord p)⁻¹) := by
  let F : Option ℕ → Pt → ℝ := fun m p =>
    match m with
    | none => 0
    | some n => signedIter n Inv.inv (a.coord p)
  have hF : ∀ m, Weak A (F m) := by
    apply Signed.of_family
    · intro m p hp
      cases m with
      | none => exact le_rfl
      | some n => exact signed_inv n (a.coord_pos hp)
    · intro m b _
      cases m with
      | none =>
        refine ⟨none, fun p _ => ?_⟩
        simp only [F, neg_zero]
        exact hasDerivAt_const _ _
      | some n =>
        by_cases h : b = a
        · subst b
          refine ⟨some (n+1), fun p hp => ?_⟩
          simp only [F, Axis.coord_self]
          exact signedIter_deriv (contDiffAt_id.fun_inv (a.coord_pos hp).ne') n
        · refine ⟨none, fun p _ => ?_⟩
          simp only [F, Axis.coord_other h, neg_zero]
          exact hasDerivAt_const _ _
  apply (hF (some 0)).congr
  intro p _
  simp [F, signedIter]

end ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop
