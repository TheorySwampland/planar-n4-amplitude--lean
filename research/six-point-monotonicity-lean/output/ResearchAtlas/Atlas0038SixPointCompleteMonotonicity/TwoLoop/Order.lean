import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.Axis

/-! The literal order of the three nested iterated derivatives in the Atlas definition. -/

namespace ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop

theorem steps_replicate (a : Axis) (n : ℕ) (f : Pt → ℝ) (p : Pt) :
    steps (List.replicate n a) f p =
      (-1 : ℝ)^n * iteratedDeriv n (fun x => f (a.replace p x)) (a.coord p) := by
  induction n generalizing p with
  | zero => simp [steps]
  | succ n ih =>
    have hc : ∀ x, a.coord (a.replace p x) = x := by cases a <;> exact fun _ => rfl
    have hr : ∀ x y, a.replace (a.replace p x) y = a.replace p y := by
      cases a <;> exact fun _ _ => rfl
    simp only [List.replicate_succ, steps, step, ih, hc, hr,
      deriv_const_mul_field, iteratedDeriv_succ, pow_succ]
    ring

def axisWord (i j k : ℕ) : List Axis :=
  List.replicate i .u ++ List.replicate j .v ++ List.replicate k .w

theorem steps_axisWord (i j k : ℕ) (f : Pt → ℝ) (p : Pt) :
    steps (axisWord i j k) f p =
      (-1 : ℝ) ^ (2 + i + j + k) * mixedPartial i j k f p := by
  obtain ⟨u, v, w⟩ := p
  simp only [axisWord, steps_append, steps_replicate, Axis.coord, Axis.replace, mixedPartial,
    iteratedDeriv_const_mul_field, pow_add]
  ring

/-- Rotation sends the coordinate being varied to the next slot. -/
def rotate (p : Pt) : Pt := (p.2.2, p.1, p.2.1)

def Axis.nextAxis : Axis → Axis
  | .u => .v
  | .v => .w
  | .w => .u

theorem rotate_mem {p : Pt} (hp : p ∈ positiveRegion) : rotate p ∈ positiveRegion := by
  obtain ⟨u, v, w⟩ := p
  exact (Reg.cycle (Reg.cycle hp))

theorem Axis.rotate_coord (a : Axis) (p : Pt) : a.nextAxis.coord (rotate p) = a.coord p := by
  cases a <;> rfl

theorem Axis.rotate_replace (a : Axis) (p : Pt) (x : ℝ) :
    a.nextAxis.replace (rotate p) x = rotate (a.replace p x) := by
  cases a <;> rfl

theorem step_rotate (a : Axis) (f : Pt → ℝ) :
    step a (f ∘ rotate) = (step a.nextAxis f) ∘ rotate := by
  funext p
  cases a <;> rfl

end ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop
