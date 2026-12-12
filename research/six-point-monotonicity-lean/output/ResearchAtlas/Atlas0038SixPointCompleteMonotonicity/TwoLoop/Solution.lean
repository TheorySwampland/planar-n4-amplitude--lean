import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.Classify
import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.RootSign
import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.Support

/-!
# Atlas 38, the two-loop coefficient

Only the definitions are taken from the challenge. Both the integral identity
and its normalization are theorems in the proof below.
-/

namespace ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop

theorem coefficient_rotate : coefficient ∘ rotate = coefficient := by
  funext p
  rcases p with ⟨u,v,w⟩
  exact (coefficient_cycle v w u).trans (coefficient_cycle u v w)

/-- Strict signs in all nonzero orders on the full positive-twistor region. -/
theorem strict_mixed (i j k : ℕ) (hn : 0 < i+j+k) (p : ℝ × ℝ × ℝ)
    (hp : p ∈ positiveRegion) : 0 < (-1 : ℝ) ^ (i+j+k) * mixedPartial i j k coefficient p := by
  have h := strict_mixed_of_three coefficient_smooth coefficient_rotate pure_sign pair_sign
    triple_sign i j k hn hp
  simpa only [pow_add, neg_sq, one_pow, one_mul] using h

/-- The two-loop case of the Atlas smoothness and sign conditions on the
positive-twistor region. Henn–Raman discuss this case in arXiv:2407.05755v3 §4. -/
theorem two_loop_complete_monotonicity : IsCompletelyMonotoneAtLoop 2 coefficient := by
  refine ⟨coefficient_smooth, ?_⟩
  rintro i j k ⟨u,v,w⟩ hp
  by_cases hn : 0 < i+j+k
  · exact (strict_mixed_of_three coefficient_smooth coefficient_rotate pure_sign pair_sign
      triple_sign i j k hn hp).le
  · obtain ⟨rfl, rfl, rfl⟩ : i = 0 ∧ j = 0 ∧ k = 0 := by omega
    simpa [mixedPartial] using coefficient_nonneg (show Reg u v w from hp)

end ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop
