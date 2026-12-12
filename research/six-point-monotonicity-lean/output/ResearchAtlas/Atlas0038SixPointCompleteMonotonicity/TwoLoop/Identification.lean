import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.Average
import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.Flux
import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.Flow
import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.Kernel

/-!
# From corner flux to the hexagon identity

The two integrated identities close without assumptions on the value of a
hexagon. The first determines the derivative along the conserved trajectory.
Its endpoint then fixes the constant. Cyclic symmetry is a consequence.
-/

namespace ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop

open Set Filter Real
open scoped Topology

variable {u v w : ℝ}

/-- Equation (3) in terms of the signed derivatives of the integral. -/
theorem transport (h : Reg u v w) :
    (v-w) * (phi u v w - u * jet 1 0 0 u v w) + v*(1-v) * jet 0 1 0 u v w
      - w*(1-w) * jet 0 0 1 u v w = slopeL u * log (v/w) :=
  (integral_densityA h).2.symm.trans <|
    fluxA h.u_pos h.u_lt h.v_pos h.v_lt h.w_pos h.w_lt (integral_densityA h).1
      (densityA_divergence h.u_pos h.v_pos h.w_pos)

/-- The second corner term, needed for (8). -/
theorem cross_flux (h : Reg u v w) :
    jet 0 1 0 u v w + jet 0 0 1 u v w - u * (jet 1 1 0 u v w + jet 1 0 1 u v w)
      + (1-v-w) * jet 0 1 1 u v w = slopeL u / (v*w) :=
  (integral_densityB h).2.symm.trans <|
    fluxB h.u_pos h.u_lt h.v_pos h.v_lt h.w_pos h.w_lt (integral_densityB h).1
      (densityB_divergence h.u_pos h.v_pos h.w_pos)

theorem phi_curve {U V W : ℝ → ℝ} {x du dv dw : ℝ} (h : Reg (U x) (V x) (W x))
    (hu : HasDerivAt U du x) (hv : HasDerivAt V dv x) (hw : HasDerivAt W dw x) :
    HasDerivAt (fun t => phi (U t) (V t) (W t))
      (-du * jet 1 0 0 (U x) (V x) (W x) - dv * jet 0 1 0 (U x) (V x) (W x)
       - dw * jet 0 0 1 (U x) (V x) (W x)) x := by
  simpa only [jet_zero] using
    jet_hasDerivAt 0 0 0 h.u_pos h.u_lt h.v_pos h.w_pos hu hv hw

/-- Formula (5) with the endpoint constant determined by the original integral. -/
theorem phi_identification (h : Reg u v w) :
    2 * rho u v w * phi u v w = fullMoment (chi u v w) - moment (mu u v w) (chi u v w)
      - moment (mu v w u) (chi u v w) - moment (mu w u v) (chi u v w) := by
  refine phi_identification_of_flow ?_ h
  intro U V W x hx hu hv hw
  refine (phi_curve hx hu hv hw).congr_deriv ?_
  rw [← transport hx]
  ring

theorem phi_rotate (h : Reg u v w) : phi w u v = phi u v w := by
  have he := phi_identification h.cycle.cycle
  rw [rho_cycle v w u, rho_cycle u v w, chi_cycle v w u, chi_cycle u v w] at he
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero h.rho_pos.ne')
  rw [he, phi_identification h]
  ring

/-- Differentiating the rotation on an open neighbourhood also permutes the first jets. -/
theorem jet_rotate (h : Reg u v w) :
    jet 1 0 0 u v w = jet 0 1 0 w u v ∧ jet 0 1 0 u v w = jet 0 0 1 w u v ∧
      jet 0 0 1 u v w = jet 1 0 0 w u v := by
  have hu : (fun x => phi w x v) =ᶠ[𝓝 u] (fun x => phi x v w) :=
    h.eventually_u.mono fun _ hx => phi_rotate hx
  have hv : (fun y => phi w u y) =ᶠ[𝓝 v] (fun y => phi u y w) :=
    h.eventually_v.mono fun _ hy => phi_rotate hy
  have hw : (fun z => phi z u v) =ᶠ[𝓝 w] (fun z => phi u v z) :=
    h.eventually_w.mono fun _ hz => phi_rotate hz
  have ru := hasDerivAt_id' u
  have rv := hasDerivAt_id' v
  have rw' := hasDerivAt_id' w
  have c := fun x y : ℝ => hasDerivAt_const x y
  refine ⟨?_, ?_, ?_⟩
  · have d := phi_curve (U := fun x => x) (V := fun _ => v) (W := fun _ => w)
      h ru (c u v) (c u w)
    have e := phi_curve (U := fun _ => w) (V := fun x => x) (W := fun _ => v)
      h.cycle.cycle (c u w) ru (c u v)
    simpa using (d.congr_of_eventuallyEq hu).unique e
  · have d := phi_curve (U := fun _ => u) (V := fun y => y) (W := fun _ => w)
      h (c v u) rv (c v w)
    have e := phi_curve (U := fun _ => w) (V := fun _ => u) (W := fun y => y)
      h.cycle.cycle (c v w) (c v u) rv
    simpa using (d.congr_of_eventuallyEq hv).unique e
  · have d := phi_curve (U := fun _ => u) (V := fun _ => v) (W := fun z => z)
      h (c w u) (c w v) rw'
    have e := phi_curve (U := fun z => z) (V := fun _ => u) (W := fun _ => v)
      h.cycle.cycle rw' (c w u) (c w v)
    simpa using (d.congr_of_eventuallyEq hw).unique e

end ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop
