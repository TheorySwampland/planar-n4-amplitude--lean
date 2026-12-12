import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.Density
import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.KernelBound
import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.Region

/-! Integrability of the combined divergences and their values in terms of signed jets. -/

namespace ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop

open MeasureTheory

def HasBoxIntegral (f : ℝ × ℝ → ℝ) (x : ℝ) : Prop :=
  IntegrableOn f box ∧ (∫ p in box, f p) = x

namespace HasBoxIntegral

variable {f g : ℝ × ℝ → ℝ} {x y : ℝ}

theorem add (hf : HasBoxIntegral f x) (hg : HasBoxIntegral g y) :
    HasBoxIntegral (fun p => f p + g p) (x + y) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  rw [integral_add hf.1 hg.1, hf.2, hg.2]

theorem sub (hf : HasBoxIntegral f x) (hg : HasBoxIntegral g y) :
    HasBoxIntegral (fun p => f p - g p) (x - y) := by
  refine ⟨hf.1.sub hg.1, ?_⟩
  rw [integral_sub hf.1 hg.1, hf.2, hg.2]

theorem scale (hf : HasBoxIntegral f x) (c : ℝ) :
    HasBoxIntegral (fun p => c * f p) (c * x) := by
  refine ⟨hf.1.const_mul c, ?_⟩
  rw [integral_const_mul, hf.2]

end HasBoxIntegral

variable {u v w : ℝ}

theorem integral_jetTerm (h : Reg u v w) (i j k : ℕ) :
    HasBoxIntegral (fun p => jetTerm 0 i j k u v w p.1 p.2) (jet i j k u v w) :=
  ⟨jetTerm_integrable 0 i j k h.u_pos h.u_lt h.v_pos h.w_pos, rfl⟩

theorem integral_densityA (h : Reg u v w) :
    HasBoxIntegral (densityA u v w) ((v-w) * (phi u v w - u * jet 1 0 0 u v w)
      + v*(1-v) * jet 0 1 0 u v w - w*(1-w) * jet 0 0 1 u v w) := by
  rw [← jet_zero]
  have hj := integral_jetTerm h
  exact ((((hj 0 0 0).sub ((hj 1 0 0).scale u)).scale (v-w)).add
    ((hj 0 1 0).scale (v*(1-v)))).sub ((hj 0 0 1).scale (w*(1-w)))

theorem integral_densityB (h : Reg u v w) :
    HasBoxIntegral (densityB u v w) (jet 0 1 0 u v w + jet 0 0 1 u v w
      - u * (jet 1 1 0 u v w + jet 1 0 1 u v w) + (1-v-w) * jet 0 1 1 u v w) := by
  have hj := integral_jetTerm h
  exact (((hj 0 1 0).add (hj 0 0 1)).sub (((hj 1 1 0).add (hj 1 0 1)).scale u)).add
    ((hj 0 1 1).scale (1-v-w))

end ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop
