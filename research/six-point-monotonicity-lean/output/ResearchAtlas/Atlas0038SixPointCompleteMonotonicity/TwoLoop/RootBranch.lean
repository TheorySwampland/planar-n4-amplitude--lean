import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.RootBasic
import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.Region

/-!
# Real roots and the weight-one term of GSVV

The two logarithmic magnitudes differ by twice the positive number
`arcosh (chi u v w)`. The quadratic equation of either exponential root
gives a product identity. All its factors are positive, so the logarithm
of the product splits without any branch correction.
-/

noncomputable section

namespace ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop

open Real

private theorem scaled_roots {s r c : ℝ} (hr : 0 < r) (hc : 1 ≤ c) (hs : s = -2 * r * c) :
    (s + √(s ^ 2 - 4 * r ^ 2)) / (2 * r ^ 2) = -(exp (-arcosh c) / r) ∧
    (s - √(s ^ 2 - 4 * r ^ 2)) / (2 * r ^ 2) = -(exp (arcosh c) / r) := by
  have hd : s ^ 2 - 4 * r ^ 2 = (2 * r) ^ 2 * (c ^ 2 - 1) := by rw [hs]; ring
  rw [hd, sqrt_mul (sq_nonneg _), sqrt_sq (by positivity), hs,
    exp_neg, exp_arcosh hc, add_sqrt_self_sq_sub_one_inv hc]
  constructor <;> field_simp <;> ring

/-- The common factor in the products for the two roots. -/
private theorem log_product_aux {u v w r b : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hu1 : u < 1) (hv1 : v < 1) (hw1 : w < 1)
    (hr : 0 < r) (hp : r ^ 2 = u*v*w)
    (hb : cosh b = (1-u-v-w) / (2 * r)) :
    log (1 + exp (log (u/r) + b)) + log (1 + exp (log (v/r) + b)) +
        log (1 + exp (log (w/r) + b)) =
      log ((1-u)*(1-v)*(1-w)) + 2 * (b - log r) := by
  let z := exp b / r
  have hz : 0 < z := div_pos (exp_pos _) hr
  have hd : 1-u-v-w = 2 * r * cosh b := by
    rw [hb, mul_div_cancel₀ _ (by positivity)]
  have hq : 1 - (1-u-v-w) * z + u*v*w * z ^ 2 = 0 := by
    rw [← hp, hd, cosh_eq, exp_neg]
    unfold z
    field_simp
    ring
  have prod : (1+u*z)*(1+v*z)*(1+w*z) = (1-u)*(1-v)*(1-w) * z ^ 2 := by
    calc
      _ = (1-u)*(1-v)*(1-w) * z ^ 2 +
          (1+z) * (1 - (1-u-v-w) * z + u*v*w * z ^ 2) := by ring
      _ = _ := by rw [hq, mul_zero, add_zero]
  have he (x : ℝ) (hx : 0 < x) : exp (log (x/r) + b) = x*z := by
    rw [exp_add, exp_log (div_pos hx hr)]
    dsimp [z]
    ring
  have hp0 : 0 < (1-u)*(1-v)*(1-w) :=
    mul_pos (mul_pos (sub_pos.mpr hu1) (sub_pos.mpr hv1)) (sub_pos.mpr hw1)
  rw [he u hu, he v hv, he w hw, ← log_mul (by positivity) (by positivity),
    ← log_mul (by positivity) (by positivity), prod, log_mul hp0.ne' (by positivity),
    log_pow, log_div (exp_pos b).ne' hr.ne', log_exp]
  norm_num

variable {u v w : ℝ}

/-- The coordinate factors multiplying the two roots in the challenge. -/
theorem Reg.root_pair (h : Reg u v w) {x : ℝ} (hx : 0 < x) :
    let s := u+v+w-1
    let δ := √(s ^ 2 - 4*u*v*w)
    let t := arcosh (chi u v w)
    x * ((s + δ) / (2*u*v*w)) = -exp (log (x / rho u v w) - t) ∧
    x * ((s - δ) / (2*u*v*w)) = -exp (log (x / rho u v w) + t) := by
  have hr := h.rho_pos
  have hs : u+v+w-1 = -2 * rho u v w * chi u v w := by
    rw [chi]
    field_simp
    ring
  obtain ⟨hp, hm⟩ := scaled_roots hr h.chi_gt.le hs
  rw [h.rho_sq, show 4 * (u*v*w) = 4*u*v*w by ring,
    show 2 * (u*v*w) = 2*u*v*w by ring] at hp hm
  dsimp only
  rw [hp, hm, sub_eq_add_neg (log _), exp_add, exp_add,
    exp_log (div_pos hx hr)]
  constructor <;> ring

private theorem log_product (h : Reg u v w) {b : ℝ} (hb : cosh b = chi u v w) :
    log (1 + exp (mu u v w + b)) + log (1 + exp (mu v w u + b)) +
        log (1 + exp (mu w u v + b)) =
      log ((1-u)*(1-v)*(1-w)) + 2 * (b - log (rho u v w)) := by
  unfold mu
  rw [rho_cycle v w u, rho_cycle u v w]
  exact log_product_aux h.u_pos h.v_pos h.w_pos h.u_lt h.v_lt h.w_lt
    h.rho_pos h.rho_sq hb

/-- The branch-sensitive identity for the sum J, valid on the Atlas region. -/
theorem Reg.j_eq (h : Reg u v w) :
    let t := arcosh (chi u v w)
    let j := fun m => ell 1 (-exp (m - t)) - ell 1 (-exp (m + t))
    j (mu u v w) + j (mu v w u) + j (mu w u v) = t := by
  have hp := log_product h (cosh_arcosh h.chi_gt.le)
  have hn := log_product h ((cosh_neg _).trans (cosh_arcosh h.chi_gt.le))
  simp only [ell_one_neg_exp, sub_eq_add_neg]
  linarith only [hp, hn]

end ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop
