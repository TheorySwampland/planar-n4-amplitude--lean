module

public import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.Definition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Two-loop coefficient

The formula of Goncharov–Spradlin–Vergu–Volovich (arXiv:1006.5703v2, eqs. (2)–(6))
gives the six-point BDS remainder. Expanding the Atlas normalization converts it to
the coefficient of the BDS-like amplitude.
-/

@[expose] public section

namespace ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop

/-- The combination of polylogarithms at x and its reciprocal in eq. (5). -/
noncomputable def ell (n : ℕ) (x : ℝ) : ℝ :=
  (polylog n x - (-1 : ℝ) ^ n * polylog n x⁻¹) / 2

/-- The function L₄ of eq. (4), with the even double factorials expanded.
Both arguments are negative on the selected region. -/
noncomputable def lFour (xp xm : ℝ) : ℝ :=
  let r := Real.log (xp * xm)
  let pair := fun n => ell n xp + ell n xm
  r ^ 4 / 384 + pair 4 - r / 2 * pair 3 + r ^ 2 / 8 * pair 2 -
    r ^ 3 / 48 * pair 1

/-- GSVV's two-loop BDS remainder, arXiv:1006.5703v2, eqs. (2)–(6).
The x⁺ and x⁻ roots are both negative on the Atlas region. This formula
retains the additive constant fixed by the adjacent-collinear limit. -/
noncomputable def remainder (p : ℝ × ℝ × ℝ) : ℝ :=
  let (u, v, w) := p
  let s := u + v + w - 1
  let root := Real.sqrt (s ^ 2 - 4 * u * v * w)
  let xp := (s + root) / (2 * u * v * w)
  let xm := (s - root) / (2 * u * v * w)
  let sumRatios := fun (f : ℝ → ℝ) => f u + f v + f w
  let j := sumRatios (fun x => ell 1 (x * xp) - ell 1 (x * xm))
  let dilogSum := sumRatios (fun x => polylog 2 (1 - x⁻¹))
  sumRatios (fun x => lFour (x * xp) (x * xm) - polylog 4 (1 - x⁻¹) / 2) -
    dilogSum ^ 2 / 8 + j ^ 4 / 24 + Real.pi ^ 2 * j ^ 2 / 12 + Real.pi ^ 4 / 72

/-- Coefficient of a² in exp(R₆ − γ_K Y / 8), using γ_K = 4a − 4ζ₂ a² + ⋯
and ζ₂ = π²/6. See arXiv:1611.08325v2 eq. (6.7) and arXiv:1111.1704v2 §6.1. -/
noncomputable def coefficient (p : ℝ × ℝ × ℝ) : ℝ :=
  let y := normalizationY p
  remainder p + Real.pi ^ 2 * y / 12 + y ^ 2 / 8

end ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop
