module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Six-point amplitude coefficients

Atlas 38 uses the positive-twistor region and BDS-like normalization of
Dixon–von Hippel–McLeod–Trnka (arXiv:1611.08325v2, §§2.1, 6.2).
The same smoothness and mixed-derivative conditions apply at each loop order.
-/

@[expose] public section

namespace ResearchAtlas.Atlas0038SixPointCompleteMonotonicity

open scoped ContDiff

/-- The positive-twistor region of Atlas 38, with the positive discriminant of
Dixon–von Hippel–McLeod–Trnka, arXiv:1611.08325v2, eq. (2.9). -/
def positiveRegion : Set (ℝ × ℝ × ℝ) :=
  {p | let (u, v, w) := p
       0 < u ∧ 0 < v ∧ 0 < w ∧ u + v + w < 1 ∧
         4 * u * v * w < (1 - u - v - w) ^ 2}

/-- The classical polylogarithm on the real branch x < 1. Integration from zero
fixes its additive constant. For weight at least two, the integrand's value at
zero does not affect the integral. All arguments used in Atlas 38 here are < 1. -/
noncomputable def polylog : ℕ → ℝ → ℝ
  | 0, x => x / (1 - x)
  | 1, x => -Real.log (1 - x)
  | n + 2, x => ∫ t in (0 : ℝ)..x, (polylog (n + 1) t / t)

/-- Contribution of one cross ratio to Y in arXiv:1611.08325v2, eq. (6.8). -/
noncomputable def yTerm (x : ℝ) : ℝ :=
  polylog 2 (1 - x) + (Real.log x) ^ 2 / 2

/-- The finite-normalization function Y of arXiv:1611.08325v2, eq. (6.8),
including one contribution from each coordinate even when two coordinates coincide. -/
noncomputable def normalizationY (p : ℝ × ℝ × ℝ) : ℝ :=
  let (u, v, w) := p
  yTerm u + yTerm v + yTerm w

/-- The independent coordinate derivatives in the order ∂uⁱ ∂vʲ ∂wᵏ of Atlas 38. -/
noncomputable def mixedPartial (i j k : ℕ) (f : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  let (u, v, w) := p
  iteratedDeriv i (fun x =>
    iteratedDeriv j (fun y =>
      iteratedDeriv k (fun z => f (x, y, z)) w) v) u

/-- The coefficient at loop order L in Atlas 38 is smooth and has the specified
sign for every mixed partial, including the derivative of order zero. -/
def IsCompletelyMonotoneAtLoop (L : ℕ) (f : ℝ × ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ f positiveRegion ∧
    ∀ (i j k : ℕ) (p : ℝ × ℝ × ℝ), p ∈ positiveRegion →
      0 ≤ (-1 : ℝ) ^ (L + i + j + k) * mixedPartial i j k f p

end ResearchAtlas.Atlas0038SixPointCompleteMonotonicity
