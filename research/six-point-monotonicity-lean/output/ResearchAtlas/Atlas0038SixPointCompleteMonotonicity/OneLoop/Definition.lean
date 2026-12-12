module

public import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.Definition

/-!
# One-loop coefficient

The one-loop coefficient of the BDS-like six-gluon MHV amplitude
uses the coupling convention of arXiv:1611.08325v2, §6.2.
-/

@[expose] public section

namespace ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.OneLoop

/-- Coefficient of the Atlas coupling a in the BDS-like finite ratio.
The BDS remainder starts at two loops and the cusp term starts with 4a,
so arXiv:1611.08325v2, eq. (6.7) gives minus one half times Y. -/
noncomputable def coefficient (p : ℝ × ℝ × ℝ) : ℝ :=
  -normalizationY p / 2

end ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.OneLoop
