import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.Basic

/-!
# The positive-twistor region

All identities below use the literal strict discriminant of the challenge.
In particular the change of variable to cosh never meets its critical point.
-/

namespace ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop

open Set Filter Real
open scoped Topology

variable {u v w : ℝ}

theorem Reg.u_pos (h : Reg u v w) : 0 < u := h.1
theorem Reg.v_pos (h : Reg u v w) : 0 < v := h.2.1
theorem Reg.w_pos (h : Reg u v w) : 0 < w := h.2.2.1
theorem Reg.sum_lt (h : Reg u v w) : u + v + w < 1 := h.2.2.2.1

theorem Reg.disc (h : Reg u v w) : 4*u*v*w < (1-u-v-w)^2 := h.2.2.2.2

theorem Reg.cycle (h : Reg u v w) : Reg v w u := by
  refine ⟨h.v_pos, h.w_pos, h.u_pos, by linarith [h.sum_lt], ?_⟩
  linarith only [h.disc]

theorem Reg.swap (h : Reg u v w) : Reg u w v := by
  refine ⟨h.u_pos, h.w_pos, h.v_pos, by linarith [h.sum_lt], ?_⟩
  linarith only [h.disc]

theorem Reg.u_lt (h : Reg u v w) : u < 1 := by
  linarith only [h.sum_lt, h.v_pos, h.w_pos]

theorem Reg.v_lt (h : Reg u v w) : v < 1 := h.cycle.u_lt
theorem Reg.w_lt (h : Reg u v w) : w < 1 := h.cycle.cycle.u_lt

theorem Reg.rho_pos (h : Reg u v w) : 0 < rho u v w :=
  Real.sqrt_pos.2 (mul_pos (mul_pos h.u_pos h.v_pos) h.w_pos)

theorem Reg.rho_sq (h : Reg u v w) : rho u v w ^ 2 = u*v*w :=
  Real.sq_sqrt (mul_pos (mul_pos h.u_pos h.v_pos) h.w_pos).le

theorem rho_cycle (u v w : ℝ) : rho v w u = rho u v w := by
  unfold rho
  rw [show v*w*u = u*v*w by ring]

theorem rho_swap (u v w : ℝ) : rho u w v = rho u v w := by
  unfold rho
  rw [show u*w*v = u*v*w by ring]

theorem chi_cycle (u v w : ℝ) : chi v w u = chi u v w := by
  unfold chi
  rw [rho_cycle u v w, show 1-v-w-u = 1-u-v-w by ring]

theorem chi_swap (u v w : ℝ) : chi u w v = chi u v w := by
  unfold chi
  rw [rho_swap u v w, show 1-u-w-v = 1-u-v-w by ring]

theorem mu_swap (u v w : ℝ) : mu u w v = mu u v w := by
  unfold mu
  rw [rho_swap u v w]

theorem Reg.chi_gt (h : Reg u v w) : 1 < chi u v w := by
  have hr := h.rho_pos
  rw [chi, one_lt_div (by positivity)]
  nlinarith only [h.rho_sq, h.disc, h.sum_lt, hr]

theorem reg_of_chi_gt (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hc : 1 < chi u v w) : Reg u v w := by
  have hr : 0 < rho u v w := Real.sqrt_pos.2 (by positivity)
  rw [chi, one_lt_div (by positivity)] at hc
  have hsq : rho u v w ^ 2 = u*v*w := Real.sq_sqrt (by positivity)
  refine ⟨hu, hv, hw, by linarith, ?_⟩
  nlinarith only [hsq, hc, hr]

theorem Reg.cosh_mu (h : Reg u v w) :
    chi u v w + cosh (mu u v w) = (1-v)*(1-w)/(2*rho u v w) := by
  have hu := h.u_pos
  have hr := h.rho_pos
  rw [chi, mu, Real.cosh_eq, Real.exp_neg, Real.exp_log (by positivity)]
  field_simp
  nlinarith only [h.rho_sq]

theorem Reg.mu_add (h : Reg u v w) : mu v w u + mu w u v = -log u := by
  have hr := h.rho_pos
  have hu := h.u_pos
  have hv := h.v_pos
  have hw := h.w_pos
  unfold mu
  rw [rho_cycle v w u, rho_cycle u v w, ← Real.log_mul (by positivity) (by positivity),
    ← Real.log_inv]
  congr 1
  field_simp
  nlinarith only [h.rho_sq]

theorem Reg.mu_sub (h : Reg u v w) : mu v w u - mu w u v = log (v/w) := by
  have hr := h.rho_pos
  have hv := h.v_pos
  have hw := h.w_pos
  unfold mu
  rw [rho_cycle v w u, rho_cycle u v w, ← Real.log_div (by positivity) (by positivity)]
  congr 1
  field_simp

theorem isOpen_positiveRegion : IsOpen positiveRegion := by
  change IsOpen ({p : ℝ × ℝ × ℝ | 0 < p.1} ∩
    ({p | 0 < p.2.1} ∩ ({p | 0 < p.2.2} ∩
    ({p | p.1 + p.2.1 + p.2.2 < 1} ∩
    {p | 4*p.1*p.2.1*p.2.2 < (1-p.1-p.2.1-p.2.2)^2}))))
  repeat' apply IsOpen.inter
  all_goals exact isOpen_lt (by fun_prop) (by fun_prop)

theorem Reg.eventually_u (h : Reg u v w) : ∀ᶠ x in 𝓝 u, Reg x v w :=
  (show Continuous (fun x : ℝ => (x, v, w)) by fun_prop).continuousAt
    (isOpen_positiveRegion.mem_nhds h)

theorem Reg.eventually_v (h : Reg u v w) : ∀ᶠ y in 𝓝 v, Reg u y w :=
  (show Continuous (fun y : ℝ => (u, y, w)) by fun_prop).continuousAt
    (isOpen_positiveRegion.mem_nhds h)

theorem Reg.eventually_w (h : Reg u v w) : ∀ᶠ z in 𝓝 w, Reg u v z :=
  (show Continuous (fun z : ℝ => (u, v, z)) by fun_prop).continuousAt
    (isOpen_positiveRegion.mem_nhds h)

end ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop
