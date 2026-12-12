import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.RootBranch
import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.ScalarBase

/-!
# The exact normalized coefficient

Equation (1) follows from the two real roots, the value of J, and the
Landen identity. In particular the normalizing square cancels the
dilogarithm square in the remainder, and the constant term is retained.
-/

noncomputable section

namespace ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop

open Real
open scoped ContDiff

private theorem coefficient_congr {u v w a b c : ℝ}
    (hs : u + v + w = a + b + c)
    (hp : u * v * w = a * b * c)
    (hf : ∀ f : ℝ → ℝ, f u + f v + f w = f a + f b + f c) :
    coefficient (u,v,w) = coefficient (a,b,c) := by
  have hy : normalizationY (u,v,w) = normalizationY (a,b,c) := hf yTerm
  have h4 : 4*u*v*w = 4*a*b*c := by linarith only [hp]
  have h2 : 2*u*v*w = 2*a*b*c := by linarith only [hp]
  have hsum : (fun f : ℝ → ℝ => f u + f v + f w) = fun f => f a + f b + f c := funext hf
  simp (config := {zeta := false}) only [coefficient, hy, remainder, hs, h4, h2, hsum]
  rfl

theorem coefficient_cycle (u v w : ℝ) : coefficient (v,w,u) = coefficient (u,v,w) :=
  coefficient_congr (by ring) (by ring) (fun _ => by ring)

theorem coefficient_swap (u v w : ℝ) : coefficient (u,w,v) = coefficient (u,v,w) :=
  coefficient_congr (by ring) (by ring) (fun _ => by ring)

/-- Equation (1) with the original integration constants. -/
theorem coefficient_eq {u v w : ℝ} (h : Reg u v w) :
    coefficient (u,v,w) =
      let t := arcosh (chi u v w)
      rootTerm u (mu u v w) t + rootTerm v (mu v w u) t + rootTerm w (mu w u v) t +
        t ^ 4 / 24 + Real.pi ^ 2 * t ^ 2 / 12 + Real.pi ^ 4 / 72 := by
  have hj := h.j_eq
  dsimp only [coefficient, normalizationY, remainder, rootTerm, mass]
  dsimp only [mu] at hj ⊢
  rw [rho_cycle v w u, rho_cycle u v w] at hj ⊢
  rw [(h.root_pair h.u_pos).1, (h.root_pair h.u_pos).2,
      (h.root_pair h.v_pos).1, (h.root_pair h.v_pos).2,
      (h.root_pair h.w_pos).1, (h.root_pair h.w_pos).2, hj,
      yTerm_eq_neg_polylog h.u_pos h.u_lt, yTerm_eq_neg_polylog h.v_pos h.v_lt,
      yTerm_eq_neg_polylog h.w_pos h.w_lt]
  ring

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E}
  {x y z : E → ℝ}

private theorem comp_rho (hx : ContDiffAt ℝ ∞ x p) (hy : ContDiffAt ℝ ∞ y p)
    (hz : ContDiffAt ℝ ∞ z p) (h : Reg (x p) (y p) (z p)) :
    ContDiffAt ℝ ∞ (fun q => rho (x q) (y q) (z q)) p :=
  ((hx.mul hy).mul hz).sqrt (mul_ne_zero (mul_ne_zero h.u_pos.ne' h.v_pos.ne') h.w_pos.ne')

private theorem comp_mu (hx : ContDiffAt ℝ ∞ x p) (hy : ContDiffAt ℝ ∞ y p)
    (hz : ContDiffAt ℝ ∞ z p) (h : Reg (x p) (y p) (z p)) :
    ContDiffAt ℝ ∞ (fun q => mu (x q) (y q) (z q)) p :=
  (hx.div (comp_rho hx hy hz h) h.rho_pos.ne').log (div_pos h.u_pos h.rho_pos).ne'

private theorem comp_t (hx : ContDiffAt ℝ ∞ x p) (hy : ContDiffAt ℝ ∞ y p)
    (hz : ContDiffAt ℝ ∞ z p) (h : Reg (x p) (y p) (z p)) :
    ContDiffAt ℝ ∞ (fun q => arcosh (chi (x q) (y q) (z q))) p := by
  have hc : ContDiffAt ℝ ∞ (fun q => chi (x q) (y q) (z q)) p :=
    (((contDiffAt_const.sub hx).sub hy).sub hz).div
      (contDiffAt_const.mul (comp_rho hx hy hz h)) (mul_ne_zero two_ne_zero h.rho_pos.ne')
  exact ContDiffAt.comp (g := arcosh) (f := fun q => chi (x q) (y q) (z q))
    p (contDiffAt_arcosh h.chi_gt) hc

end Smooth

/-- Smoothness on the open region of the comparator, including coincident coordinates. -/
theorem coefficient_smooth : ContDiffOn ℝ ∞ coefficient positiveRegion := by
  apply ContDiffOn.congr (f := fun p : ℝ × ℝ × ℝ =>
    let t := arcosh (chi p.1 p.2.1 p.2.2)
    rootTerm p.1 (mu p.1 p.2.1 p.2.2) t + rootTerm p.2.1 (mu p.2.1 p.2.2 p.1) t +
      rootTerm p.2.2 (mu p.2.2 p.1 p.2.1) t + t ^ 4 / 24 +
      Real.pi ^ 2 * t ^ 2 / 12 + Real.pi ^ 4 / 72)
  · intro p hp
    have h : Reg p.1 p.2.1 p.2.2 := hp
    have hu : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ => q.1) p := contDiffAt_fst
    have hv : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ => q.2.1) p := contDiffAt_snd.fst
    have hw : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ => q.2.2) p := contDiffAt_snd.snd
    have ht := comp_t hu hv hw h
    have fu := contDiffAt_rootTerm hu (comp_mu hu hv hw h) ht h.u_pos h.u_lt
    have fv := contDiffAt_rootTerm hv (comp_mu hv hw hu h.cycle) ht h.v_pos h.v_lt
    have fw := contDiffAt_rootTerm hw (comp_mu hw hu hv h.cycle.cycle) ht h.w_pos h.w_lt
    exact (((((fu.add fv).add fw).add ((ht.pow 4).div_const 24)).add
      ((contDiffAt_const.mul (ht.pow 2)).div_const 12)).add contDiffAt_const).contDiffWithinAt
  · rintro ⟨u,v,w⟩ h
    exact coefficient_eq h

end ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop
