import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.Basic

/-!
# Signed derivatives of the hexagon kernel

The index `r` tracks the extra numerator in the two-variable identity (7).
The factors `(r+j+k)!` specialize to the derivatives of `N⁻¹` and `N⁻²`
at `r = 0` and `r = 1` respectively.
-/

noncomputable section

namespace ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop

open MeasureTheory

/-- Signed derivative integrand for (2) and its auxiliary kernel in (7). -/
def jetTerm (r i j k : ℕ) (u v w a b : ℝ) : ℝ :=
  ((-1 : ℝ)^i * iteratedDeriv i slopeL (u*a*b) * (a*b)^i) *
    (((r+j+k).factorial : ℝ) * ((1-a)*(1-b))^r * (a*(1-b))^j * (b*(1-a))^k /
      denom v w a b ^ (r+j+k+1))

/-- Orders `(i,j,k)` in the three parameters of (2), with the alternating sign included. -/
def jet (i j k : ℕ) (u v w : ℝ) : ℝ := ∫ p in box, jetTerm 0 i j k u v w p.1 p.2

/-- Analogous signed derivatives of the auxiliary positive integral in (7). -/
def extra (i j k : ℕ) (u v w : ℝ) : ℝ := ∫ p in box, jetTerm 1 i j k u v w p.1 p.2

theorem jet_zero (u v w : ℝ) : jet 0 0 0 u v w = phi u v w := by
  simp [jet, jetTerm, phi, kern, div_eq_mul_inv]

end ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop
