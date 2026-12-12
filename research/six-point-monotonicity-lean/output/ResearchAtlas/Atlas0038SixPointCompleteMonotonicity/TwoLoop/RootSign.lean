import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.Root
import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.Mass

/-!
# The value bound at order zero

The paired terms have fixed sign for both orientations of the defining
integral. Strict positivity already follows from the negative fourth
polylogarithm at `1 - x⁻¹`.
-/

namespace ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop

open Real

theorem rootTerm_pos {x : ℝ} (hx : 0 < x) (hx1 : x < 1) (m t : ℝ) :
    0 < rootTerm x m t := by
  have harg : 1 - x⁻¹ < 0 := sub_neg.mpr ((one_lt_inv₀ hx).mpr hx1)
  have hfour : polylog 4 (1 - x⁻¹) / 2 < 0 :=
    div_neg_of_neg_of_pos (polylog_neg 3 harg) zero_lt_two
  have hy : 0 < yTerm x := by
    rw [yTerm_eq_neg_polylog hx hx1]
    exact neg_pos.mpr (polylog_neg 1 harg)
  exact add_pos (sub_pos.mpr (hfour.trans_le (mass_nonneg m t)))
    (mul_pos (by positivity) hy)

/-- The strict lower bound of Theorem 1 on the original region. -/
theorem coefficient_gt {u v w : ℝ} (h : Reg u v w) :
    Real.pi ^ 4 / 72 < coefficient (u,v,w) := by
  rw [coefficient_eq h]
  dsimp only
  apply lt_add_of_pos_left
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
    (add_pos (add_pos (rootTerm_pos h.u_pos h.u_lt _ _) (rootTerm_pos h.v_pos h.v_lt _ _))
      (rootTerm_pos h.w_pos h.w_lt _ _)) (by positivity)) (by positivity)

theorem coefficient_nonneg {u v w : ℝ} (h : Reg u v w) :
    0 ≤ coefficient (u,v,w) :=
  le_trans (by positivity) (coefficient_gt h).le

end ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop
