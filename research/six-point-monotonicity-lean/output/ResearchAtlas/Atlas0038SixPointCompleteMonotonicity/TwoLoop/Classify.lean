import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.Commute
import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.Restriction

/-! Classify all mixed partials by their set of active coordinates. -/

namespace ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop

variable {f : Pt → ℝ} {p : Pt}

private theorem strict_word {A : Axis → Prop} {l : List Axis} (hf : Smooth f)
    (hp : p ∈ positiveRegion) (front back : List Axis) (h : Strict A (steps back f))
    (he : List.Perm l (front ++ back)) (ha : ∀ a ∈ front, A a) :
    0 < steps l f p := by
  rw [steps_perm hf he hp, steps_append]
  exact h.apply_steps front ha p hp

/-- Only the derivative in u, the pair (u,v), and the triple are needed.
Cyclic invariance provides the other representatives, and Schwarz symmetry
allows the selected letters to be applied first. -/
theorem strict_mixed_of_three (hs : Smooth f) (hrot : f ∘ rotate = f)
    (hu : Strict AlongU (step .u f))
    (hvu : Strict AlongUV (step .v (step .u f)))
    (hwvu : Strict AlongAll (step .w (step .v (step .u f))))
    (i j k : ℕ) (hn : 0 < i+j+k) (hp : p ∈ positiveRegion) :
    0 < (-1 : ℝ) ^ (2+i+j+k) * mixedPartial i j k f p := by
  have hw : Strict (fun a => a = .w) (step .w f) := by
    rw [← hrot, step_rotate]
    exact hu.rotate_axes.restrict (fun _ h => by cases h; rfl) (fun _ hx => hx)
  have hv : Strict (fun a => a = .v) (step .v f) := by
    rw [← hrot, step_rotate]
    exact hw.rotate_axes.restrict (fun _ h => by cases h; rfl) (fun _ hx => hx)
  have huw : Strict (fun a => a ≠ .v) (step .u (step .w f)) := by
    rw [← hrot, step_rotate, step_rotate]
    refine hvu.rotate_axes.restrict ?_ (fun _ hx => hx)
    intro a ha he
    apply ha
    cases a <;> simp [Axis.nextAxis] at he ⊢
  have hwv : Strict (fun a => a ≠ .u) (step .w (step .v f)) := by
    rw [← hrot, step_rotate, step_rotate]
    refine huw.rotate_axes.restrict ?_ (fun _ hx => hx)
    intro a ha he
    apply ha
    cases a <;> simp [Axis.nextAxis] at he ⊢
  rw [← steps_axisWord]
  cases i <;> cases j <;> cases k
  · exact False.elim (by omega)
  · rename_i k
    exact strict_word hs hp (axisWord 0 0 k) [.w] hw
      (by simp [axisWord, List.replicate_succ']) (by simp [axisWord, List.mem_replicate])
  · rename_i j
    exact strict_word hs hp (axisWord 0 j 0) [.v] hv
      (by simp [axisWord, List.replicate_succ']) (by simp [axisWord, List.mem_replicate])
  · rename_i j k
    refine strict_word hs hp (axisWord 0 j k) [.w,.v] hwv ?_ ?_
    · apply List.perm_iff_count.mpr
      intro a
      cases a <;> simp [axisWord, List.count_replicate]
    · intro a ha he
      subst a
      simp [axisWord, List.mem_replicate] at ha
  · rename_i i
    exact strict_word hs hp (axisWord i 0 0) [.u] hu
      (by simp [axisWord, List.replicate_succ']) (by simp [axisWord, List.mem_replicate, AlongU])
  · rename_i i k
    refine strict_word hs hp (axisWord i 0 k) [.u,.w] huw ?_ ?_
    · apply List.perm_iff_count.mpr
      intro a
      cases a <;> simp [axisWord, List.count_replicate]
    · intro a ha he
      subst a
      simp [axisWord, List.mem_replicate] at ha
  · rename_i i j
    refine strict_word hs hp (axisWord i j 0) [.v,.u] hvu ?_ ?_
    · apply List.perm_iff_count.mpr
      intro a
      cases a <;> simp [axisWord, List.count_replicate]
    · intro a ha he
      subst a
      simp [axisWord, List.mem_replicate] at ha
  · rename_i i j k
    refine strict_word hs hp (axisWord i j k) [.w,.v,.u] hwvu ?_ (fun _ _ => trivial)
    apply List.perm_iff_count.mpr
    intro a
    cases a <;> simp [axisWord, List.count_replicate]

end ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop
