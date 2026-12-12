import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.Axis

/-!
# Signs along a prescribed set of axes

`WordSign A P n f` asks that an ordered word of length n in A has the
property P after applying the n minus signs. For sums and products we
distinguish strict from weak signs. Each induction step uses actual
differentiability in the relevant coordinate.
-/

namespace ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop

open Set

def SliceDiff (a : Axis) (f : Pt → ℝ) : Prop :=
  ∀ p ∈ positiveRegion, DifferentiableAt ℝ (fun x => f (a.replace p x)) (a.coord p)

def WordSign (A : Axis → Prop) (P : ℝ → Prop) : ℕ → (Pt → ℝ) → Prop
  | 0, f => ∀ p ∈ positiveRegion, P (f p)
  | n+1, f => ∀ a, A a → SliceDiff a f ∧ WordSign A P n (step a f)

def Signed (A : Axis → Prop) (P : ℝ → Prop) (f : Pt → ℝ) : Prop :=
  ∀ n, WordSign A P n f

abbrev Weak (A : Axis → Prop) (f : Pt → ℝ) := Signed A (0 ≤ ·) f
abbrev Strict (A : Axis → Prop) (f : Pt → ℝ) := Signed A (0 < ·) f

variable {A : Axis → Prop} {P Q R : ℝ → Prop} {n : ℕ} {f g : Pt → ℝ}

theorem SliceDiff.congr {a : Axis} (hf : SliceDiff a f) (he : EqOn f g positiveRegion) :
    SliceDiff a g := by
  intro p hp
  exact (hf p hp).congr_of_eventuallyEq
    ((a.eventually_mem hp).mono fun _ hx => (he hx).symm)

theorem WordSign.congr (hf : WordSign A P n f) (he : EqOn f g positiveRegion) :
    WordSign A P n g := by
  induction n generalizing f g with
  | zero =>
    intro p hp
    rw [← he hp]
    exact hf p hp
  | succ n ih =>
    intro a ha
    exact ⟨(hf a ha).1.congr he, ih (hf a ha).2 (step_congr a he)⟩

theorem Signed.congr (hf : Signed A P f) (he : EqOn f g positiveRegion) :
    Signed A P g := fun n => (hf n).congr he

theorem Signed.derivative (hf : Signed A P f) {a : Axis} (ha : A a) :
    Signed A P (step a f) := fun n => (hf (n+1) a ha).2

theorem Signed.diff (hf : Signed A P f) {a : Axis} (ha : A a) : SliceDiff a f :=
  (hf 1 a ha).1

theorem Signed.apply_steps (hf : Signed A P f) (l : List Axis) (hl : ∀ a ∈ l, A a)
    (p : Pt) (hp : p ∈ positiveRegion) : P (steps l f p) := by
  induction l using List.reverseRecOn generalizing f with
  | nil => exact hf 0 p hp
  | append_singleton l a ih =>
    rw [steps_append]
    exact ih (hf.derivative (a := a) (hl a (by simp)))
      (fun b hb => hl b (List.mem_append_left _ hb))

theorem WordSign.add (hf : WordSign A P n f) (hg : WordSign A Q n g)
    (hadd : ∀ x y, P x → Q y → R (x + y)) : WordSign A R n (fun p => f p + g p) := by
  induction n generalizing f g with
  | zero => exact fun p hp => hadd _ _ (hf p hp) (hg p hp)
  | succ n ih =>
    intro a ha
    have hdf := (hf a ha).1
    have hdg := (hg a ha).1
    refine ⟨fun p hp => (hdf p hp).fun_add (hdg p hp), ?_⟩
    apply (ih (hf a ha).2 (hg a ha).2).congr
    intro p hp
    simp only [step, deriv_fun_add (hdf p hp) (hdg p hp), neg_add]

theorem Signed.add (hf : Signed A P f) (hg : Signed A Q g)
    (hadd : ∀ x y, P x → Q y → R (x + y)) : Signed A R (fun p => f p + g p) :=
  fun n => (hf n).add (hg n) hadd

theorem Signed.scale (hf : Signed A P f) (c : ℝ) (hc : ∀ x, P x → Q (c*x)) :
    Signed A Q (fun p => c * f p) := by
  intro n
  induction n generalizing f with
  | zero => exact fun p hp => hc _ (hf 0 p hp)
  | succ n ih =>
    intro a ha
    refine ⟨fun p hp => (hf.diff ha p hp).const_mul c, ?_⟩
    apply (ih (hf.derivative ha)).congr
    intro p _
    simp only [step, deriv_const_mul_field, mul_neg]

theorem Signed.mul_nonneg (hf : Weak A f) (hg : Weak A g) : Weak A (fun p => f p * g p) := by
  intro n
  induction n generalizing f g with
  | zero => exact fun p hp => mul_nonneg (hf 0 p hp) (hg 0 p hp)
  | succ n ih =>
    intro a ha
    have hdf := hf.diff ha
    have hdg := hg.diff ha
    refine ⟨fun p hp => (hdf p hp).fun_mul (hdg p hp), ?_⟩
    have hl := ih (hf.derivative ha) hg
    have hr := ih hf (hg.derivative ha)
    apply (hl.add (R := (0 ≤ ·)) hr (fun _ _ => add_nonneg)).congr
    intro p hp
    simp only [step, deriv_fun_mul (hdf p hp) (hdg p hp), Axis.replace_coord]
    ring

theorem Signed.of_family {ι : Type*} (F : ι → Pt → ℝ)
    (hP : ∀ i p, p ∈ positiveRegion → P (F i p))
    (hd : ∀ i a, A a → ∃ j, ∀ p ∈ positiveRegion,
      HasDerivAt (fun x => F i (a.replace p x)) (-F j p) (a.coord p)) :
    ∀ i, Signed A P (F i) := by
  intro i n
  induction n generalizing i with
  | zero => exact hP i
  | succ n ih =>
    intro a ha
    obtain ⟨j, hj⟩ := hd i a ha
    refine ⟨fun p hp => (hj p hp).differentiableAt, (ih j).congr ?_⟩
    intro p hp
    rw [step, (hj p hp).deriv, neg_neg]

theorem weak_of_constant_slices (hf : ∀ p ∈ positiveRegion, 0 ≤ f p)
    (hconst : ∀ a, A a → ∀ p x, f (a.replace p x) = f p) : Weak A f := by
  let F : Bool → Pt → ℝ := fun b p => if b then f p else 0
  refine Signed.of_family (A := A) (P := (0 ≤ ·)) F ?_ ?_ true
  · intro b p hp
    cases b
    · exact le_rfl
    · exact hf p hp
  · intro b a ha
    refine ⟨false, fun p _ => ?_⟩
    cases b <;> simp only [F, hconst a ha, Bool.false_eq_true, ite_false, ite_true, neg_zero]
    all_goals exact hasDerivAt_const _ _

end ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop
