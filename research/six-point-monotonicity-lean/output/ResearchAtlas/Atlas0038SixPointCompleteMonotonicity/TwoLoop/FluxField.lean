import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.Basic

/-!
# Removing the corner singularities in the two flux identities

Write `x = 1-a`, `y = 1-b`. The linear part of `denom` at the upper corner is
`corner = w*x + v*y`. Subtract the divergence-free fields
`L(u) (v,-w)/corner` and `L(u) (x,y)/corner²` on the open square. The
remaining fields admit integrable bounds along the sides. The subtracted
terms at the two lower sides will give the corner fluxes in (3) and (8).
-/

noncomputable section
namespace ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop

def corner (v w a b : ℝ) : ℝ := w*(1-a) + v*(1-b)

/-- First component in (3). Use the negative of the swapped component for the second. -/
def edgeA (u v w a b : ℝ) : ℝ :=
  v*a*kern u v w a b - v*slopeL u / corner v w a b

/-- First component in (8). Use the swapped component for the second. -/
def edgeB (u v w a b : ℝ) : ℝ :=
  (1-a)*a*b*slopeL (u*a*b) / denom v w a b ^ 2 -
    (1-a)*slopeL u / corner v w a b ^ 2

end ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop
