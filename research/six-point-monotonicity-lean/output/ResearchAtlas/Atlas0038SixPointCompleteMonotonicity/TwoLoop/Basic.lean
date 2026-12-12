import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.Definition
import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.Polylog
import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.Sign
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Real coordinates, the auxiliary moment and the two-dimensional hexagon kernel. -/

noncomputable section

namespace ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop

open Set Real MeasureTheory
open scoped ContDiff Topology

abbrev Reg (u v w : ℝ) : Prop := (u, v, w) ∈ positiveRegion

def rho (u v w : ℝ) : ℝ := √(u * v * w)

def chi (u v w : ℝ) : ℝ := (1 - u - v - w) / (2 * rho u v w)

def mu (u v w : ℝ) : ℝ := log (u / rho u v w)

def moment (m c : ℝ) : ℝ := ∫ s in (0 : ℝ)..m, s ^ 2 / (c + cosh s)

def fullMoment (c : ℝ) : ℝ := ∫ s in Ioi (0 : ℝ), s ^ 2 / (c + cosh s)

def slopeL (s : ℝ) : ℝ := dslope Real.log 1 s

def denom (v w a b : ℝ) : ℝ :=
  (1-a)*(1-b) + v*a*(1-b) + w*b*(1-a)

def kern (u v w a b : ℝ) : ℝ := slopeL (u*a*b) / denom v w a b

abbrev box : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo 0 1

def phi (u v w : ℝ) : ℝ := ∫ p in box, kern u v w p.1 p.2

def scalarTerm (u v w : ℝ) : ℝ :=
  -(log u * (log u ^ 2 / 6 + log (v/w) ^ 2 / 2 + Real.pi ^ 2 / 3) +
      2 * polylog 3 (1 - u⁻¹)) / (u * (1-u))

end ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop
