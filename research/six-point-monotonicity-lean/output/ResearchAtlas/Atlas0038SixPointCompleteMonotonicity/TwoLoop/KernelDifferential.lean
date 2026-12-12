import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.KernelBound
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# The derivative of the integrand as a linear map

Working in the parameter product gives the derivative along an arbitrary
curve differentiable at one point, without a bound on its velocity nearby.
-/

noncomputable section

namespace ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.Kernel

open Set Real Filter MeasureTheory
open scoped Topology

private def xProj : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
private def yProj : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
private def zProj : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

/-- The three coefficients are the *negative* first-order partials. -/
def lin (x y z : ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (-x) • xProj - y • yProj - z • zProj

theorem lin_apply (x y z : ℝ) (h : ℝ × ℝ × ℝ) :
    lin x y z h = -x * h.1 - y * h.2.1 - z * h.2.2 := rfl

theorem norm_lin_le (x y z : ℝ) :
    ‖lin x y z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro h
  rw [lin_apply, add_mul, add_mul]
  have hh := norm_snd_le h
  refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [norm_mul, norm_neg]
    exact mul_le_mul_of_nonneg_left (norm_fst_le h) (norm_nonneg _)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((norm_fst_le h.2).trans hh) (norm_nonneg _)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((norm_snd_le h.2).trans hh) (norm_nonneg _)

variable {α : Type} [MeasurableSpace α] {μ : Measure α} {f g h : α → ℝ}

theorem lin_integrable (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) :
    Integrable (fun p => lin (f p) (g p) (h p)) μ :=
  ((hf.neg.smul_const xProj).sub (hg.smul_const yProj)).sub (hh.smul_const zProj)

theorem integral_lin (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) :
    (∫ p, lin (f p) (g p) (h p) ∂μ) = lin (∫ p, f p ∂μ) (∫ p, g p ∂μ) (∫ p, h p ∂μ) := by
  have hf' : Integrable (fun p => -f p) μ := hf.neg
  have hx := hf'.smul_const xProj
  have hy := hg.smul_const yProj
  have hz := hh.smul_const zProj
  unfold lin
  rw [integral_sub (hx.sub' hy) hz, integral_sub hx hy, integral_smul_const,
    integral_smul_const, integral_smul_const, integral_neg]

private theorem power_deriv (n : ℕ) (c : ℝ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun t => c / t^(n+1)) (-((n+1 : ℝ) * c / z^(n+1+1))) z := by
  refine ((hasDerivAt_const z c).fun_div ((hasDerivAt_id' z).fun_pow (n+1))
    (pow_ne_zero _ hz.ne')).congr_deriv ?_
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp
  ring

variable {u v w a b : ℝ}

set_option maxHeartbeats 450000 in
private theorem right_deriv (r j k : ℕ) (u : ℝ) (hN : 0 < denom v w a b) :
    HasFDerivAt (fun x : ℝ × ℝ × ℝ => rightCoef r j k x.2.1 x.2.2 a b)
      (-rightCoef r (j+1) k v w a b • yProj - rightCoef r j (k+1) v w a b • zProj) (u,v,w) := by
  have hy : HasFDerivAt (fun x : ℝ × ℝ × ℝ => x.2.1) yProj (u,v,w) := hasFDerivAt_snd.fst
  have hz : HasFDerivAt (fun x : ℝ × ℝ × ℝ => x.2.2) zProj (u,v,w) := hasFDerivAt_snd.snd
  have hd := (((hy.mul_const a).mul_const (1-b)).const_add ((1-a)*(1-b))).fun_add
    ((hz.mul_const b).mul_const (1-a))
  let c := ((r+j+k).factorial : ℝ) * ((1-a)*(1-b))^r * (a*(1-b))^j * (b*(1-a))^k
  have h := (power_deriv (r+j+k) c hN).comp_hasFDerivAt (u,v,w) hd
  refine h.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro x
  change -((((r+j+k : ℕ) : ℝ)+1) * c / denom v w a b^(r+j+k+1+1)) *
      ((1-b) * (a * yProj x) + (1-a) * (b * zProj x)) =
    -rightCoef r (j+1) k v w a b * yProj x - rightCoef r j (k+1) v w a b * zProj x
  unfold rightCoef
  rw [show r + (j+1) + k = r + j + k + 1 by omega,
    show r + j + (k+1) = r + j + k + 1 by omega,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add _ 1, Nat.cast_one,
    pow_succ _ j, pow_succ _ k]
  dsimp only [c]
  ring

private theorem left_deriv (i : ℕ) (v w : ℝ) (hs : 0 < u*a*b) :
    HasFDerivAt (fun x : ℝ × ℝ × ℝ => slopeCoef i (x.1*a*b) * (a*b)^i)
      (-(slopeCoef (i+1) (u*a*b) * (a*b)^(i+1)) • xProj) (u,v,w) := by
  have hx : HasFDerivAt (fun x : ℝ × ℝ × ℝ => x.1) xProj (u,v,w) := hasFDerivAt_fst
  have h := (slopeCoef_deriv i hs).comp_hasFDerivAt (u,v,w) ((hx.mul_const a).mul_const b)
  refine (h.mul_const ((a*b)^i)).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro x
  change (a*b)^i * (-slopeCoef (i+1) (u*a*b) * (b * (a * xProj x))) =
    -(slopeCoef (i+1) (u*a*b) * (a*b)^(i+1)) * xProj x
  rw [pow_succ]
  ring

theorem term_deriv (r i j k : ℕ) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) :
    HasFDerivAt (fun x : ℝ × ℝ × ℝ => jetTerm r i j k x.1 x.2.1 x.2.2 a b)
      (lin (jetTerm r (i+1) j k u v w a b) (jetTerm r i (j+1) k u v w a b)
        (jetTerm r i j (k+1) u v w a b)) (u,v,w) := by
  have hl := left_deriv i v w (mul_pos (mul_pos hu ha.1) hb.1)
  have hr := right_deriv r j k u (denom_pos hv hw ha hb)
  refine (hl.fun_mul hr).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro x
  change (slopeCoef i (u*a*b) * (a*b)^i) *
    (-rightCoef r (j+1) k v w a b * yProj x - rightCoef r j (k+1) v w a b * zProj x) +
    rightCoef r j k v w a b * (-(slopeCoef (i+1) (u*a*b) * (a*b)^(i+1)) * xProj x) =
    -(slopeCoef (i+1) (u*a*b) * (a*b)^(i+1) * rightCoef r j k v w a b) * xProj x -
    (slopeCoef i (u*a*b) * (a*b)^i * rightCoef r (j+1) k v w a b) * yProj x -
    (slopeCoef i (u*a*b) * (a*b)^i * rightCoef r j (k+1) v w a b) * zProj x
  ring

end ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.Kernel
