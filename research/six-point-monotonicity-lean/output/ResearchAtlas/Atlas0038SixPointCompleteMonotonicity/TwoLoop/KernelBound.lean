import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.KernelSlope
import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.Bound

/-!
# Domination on a common neighborhood of the three parameters

Assume `d ≤ u ≤ 1-d` and `d ≤ v,w`. Each additional affine factor divided by
`N` is at most `1/d`. At positive orders in `u` no logarithmic singularity
remains. Thus every fixed derivative is dominated by a constant times the
same integrable function on the open unit square.
-/

noncomputable section

namespace ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop

open Set Real Filter MeasureTheory
open scoped Topology

namespace Kernel

variable {d u v w a b : ℝ}

def leftBound (d : ℝ) : ℕ → ℝ
  | 0 => (1 + |log d|) / d
  | n+1 => (n.factorial : ℝ) / d^(n+1) / d

theorem leftBound_nonneg (i : ℕ) (hd : 0 < d) : 0 ≤ leftBound d i := by
  cases i <;> simp only [leftBound] <;> positivity

private theorem left_le (i : ℕ) (hd : 0 < d) (hu : d ≤ u) (hu1 : u ≤ 1-d)
    (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) :
    slopeCoef i (u*a*b) * (a*b)^i ≤ leftBound d i * (1 + |log a| + |log b|) := by
  cases i with
  | zero =>
    have h0 := hd.trans_le hu
    have h1 : u < 1 := by linarith
    have hl : |log u| ≤ |log d| := by
      rw [abs_of_nonpos (Real.log_nonpos h0.le h1.le)]
      exact (neg_le_neg (Real.log_le_log hd hu)).trans (neg_le_abs _)
    rw [slopeCoef_zero, pow_zero, mul_one, leftBound, div_mul_eq_mul_div]
    refine (slopeL_le_log h0 h1 ha hb).trans ?_
    refine div_le_div₀ (by positivity) ?_ hd (by linarith)
    nlinarith [mul_nonneg (abs_nonneg (log d)) (abs_nonneg (log a)),
      mul_nonneg (abs_nonneg (log d)) (abs_nonneg (log b))]
  | succ n =>
    apply (scaled_coef_le n hd hu hu1 ha hb).trans
    exact le_mul_of_one_le_right (by positivity) (by linarith [abs_nonneg (log a), abs_nonneg (log b)])

def rightCoef (r j k : ℕ) (v w a b : ℝ) : ℝ :=
  ((r+j+k).factorial : ℝ) * ((1-a)*(1-b))^r * (a*(1-b))^j * (b*(1-a))^k /
    denom v w a b ^ (r+j+k+1)

theorem right_nonneg (r j k : ℕ) (hv : 0 < v) (hw : 0 < w)
    (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) :
    0 ≤ rightCoef r j k v w a b := by
  have ha₀ := ha.1
  have hb₀ := hb.1
  have ha₁ := sub_pos.mpr ha.2
  have hb₁ := sub_pos.mpr hb.2
  have hN := denom_pos hv hw ha hb
  unfold rightCoef
  positivity

private theorem right_le (r j k : ℕ) (hd : 0 < d) (hd1 : d ≤ 1) (hv : d ≤ v) (hw : d ≤ w)
    (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) :
    rightCoef r j k v w a b ≤ (r+j+k).factorial / d^(r+j+k) / denom v w a b := by
  have ha₀ := ha.1
  have hb₀ := hb.1
  have ha₁ := sub_pos.mpr ha.2
  have hb₁ := sub_pos.mpr hb.2
  have hv₀ := hd.trans_le hv
  have hw₀ := hd.trans_le hw
  have hN := denom_pos hv₀ hw₀ ha hb
  have hA : (1-a)*(1-b) ≤ denom v w a b / d := by
    rw [le_div_iff₀ hd, denom]
    exact (mul_le_of_le_one_right (by positivity) hd1).trans
      ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
  have hB : a*(1-b) ≤ denom v w a b / d := by
    rw [le_div_iff₀ hd, denom]
    calc
      _ ≤ a*(1-b)*v := mul_le_mul_of_nonneg_left hv (by positivity)
      _ = v*a*(1-b) := by ring
      _ ≤ _ := (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  have hC : b*(1-a) ≤ denom v w a b / d := by
    rw [le_div_iff₀ hd, denom]
    calc
      _ ≤ b*(1-a)*w := mul_le_mul_of_nonneg_left hw (by positivity)
      _ = w*b*(1-a) := by ring
      _ ≤ _ := le_add_of_nonneg_left (by positivity)
  unfold rightCoef
  calc
    _ ≤ ((r+j+k).factorial : ℝ) * (denom v w a b / d)^(r+j+k) / denom v w a b ^ (r+j+k+1) := by
      rw [pow_add (_ / _), pow_add (_ / _), ← mul_assoc, ← mul_assoc]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul (mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hA r) (by positivity))
        (pow_le_pow_left₀ (by positivity) hB j) (by positivity) (by positivity))
        (pow_le_pow_left₀ (by positivity) hC k) (by positivity) (by positivity)
    _ = _ := by rw [div_pow, pow_succ]; field_simp

def boundConst (r i j k : ℕ) (d : ℝ) : ℝ :=
  leftBound d i * ((r+j+k).factorial / d^(r+j+k)) * d⁻¹

theorem term_nonneg (r i j k : ℕ) (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hw : 0 < w)
    (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) :
    0 ≤ jetTerm r i j k u v w a b :=
  mul_nonneg (mul_nonneg
    (slopeCoef_nonneg i (mul_pos (mul_pos hu ha.1) hb.1) ((arg_lt hu ha hb).trans hu1))
    (pow_nonneg (mul_pos ha.1 hb.1).le i)) (right_nonneg r j k hv hw ha hb)

theorem term_bound (r i j k : ℕ) (hd : 0 < d) (hu : d ≤ u) (hu1 : u ≤ 1-d)
    (hv : d ≤ v) (hw : d ≤ w) (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) :
    ‖jetTerm r i j k u v w a b‖ ≤ boundConst r i j k d * major a b := by
  have hv₀ := hd.trans_le hv
  have hw₀ := hd.trans_le hw
  have hd1 : d ≤ 1 := by linarith
  have hl := leftBound_nonneg i hd
  rw [Real.norm_eq_abs, abs_of_nonneg (term_nonneg r i j k (hd.trans_le hu) (by linarith)
    hv₀ hw₀ ha hb)]
  refine (mul_le_mul (left_le i hd hu hu1 ha hb) (right_le r j k hd hd1 hv hw ha hb)
    (right_nonneg r j k hv₀ hw₀ ha hb) (by positivity)).trans ?_
  calc
    _ = leftBound d i * ((r+j+k).factorial / d^(r+j+k)) *
          ((1 + |log a| + |log b|) / denom v w a b) := by ring
    _ ≤ leftBound d i * ((r+j+k).factorial / d^(r+j+k)) * (d⁻¹ * major a b) :=
      mul_le_mul_of_nonneg_left (major_div_denom hd hd1 hv hw ha hb) (by positivity)
    _ = _ := by rw [boundConst, mul_assoc _ d⁻¹]

theorem local_size (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hw : 0 < w) :
    ∃ d : ℝ, 0 < d ∧ d < u ∧ u < 1 - d ∧ d < v ∧ d < w := by
  obtain ⟨d, hd, hm⟩ := exists_between (lt_min hu (lt_min (sub_pos.mpr hu1) (lt_min hv hw)))
  simp only [lt_min_iff] at hm
  exact ⟨d, hd, hm.1, by linarith [hm.2.1], hm.2.2⟩

theorem term_continuous (r i j k : ℕ) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    ContinuousOn (fun p : ℝ × ℝ => jetTerm r i j k u v w p.1 p.2) box := by
  intro p hp
  have hN := denom_pos hv hw hp.1 hp.2
  have hs := ((slopeCoef_deriv i (mul_pos (mul_pos hu hp.1.1) hp.2.1)).continuousAt).comp
    (f := fun q : ℝ × ℝ => u * q.1 * q.2) (by fun_prop : ContinuousAt _ p)
  change ContinuousWithinAt (fun q : ℝ × ℝ =>
    (slopeCoef i (u*q.1*q.2) * (q.1*q.2)^i) * rightCoef r j k v w q.1 q.2) box p
  apply ContinuousAt.continuousWithinAt
  apply ContinuousAt.mul (hs.mul (by fun_prop))
  have hn : ContinuousAt (fun q : ℝ × ℝ => ((r+j+k).factorial : ℝ) *
      ((1-q.1)*(1-q.2))^r * (q.1*(1-q.2))^j * (q.2*(1-q.1))^k) p := by fun_prop
  have hd : ContinuousAt (fun q : ℝ × ℝ => denom v w q.1 q.2 ^ (r+j+k+1)) p := by
    unfold denom
    fun_prop
  exact hn.div hd (pow_ne_zero _ hN.ne')

theorem box_meas : MeasurableSet box := measurableSet_Ioo.prod measurableSet_Ioo

end Kernel

open Kernel

theorem jetTerm_integrable (r i j k : ℕ) {u v w : ℝ}
    (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hw : 0 < w) :
    IntegrableOn (fun p : ℝ × ℝ => jetTerm r i j k u v w p.1 p.2) box := by
  obtain ⟨d, hd, hdu, hdu1, hdv, hdw⟩ := local_size hu hu1 hv hw
  refine (major_integrable.const_mul (boundConst r i j k d)).mono'
    ((term_continuous r i j k hu hv hw).aestronglyMeasurable box_meas) ?_
  filter_upwards [ae_restrict_mem box_meas] with p hp
  exact term_bound r i j k hd hdu.le hdu1.le hdv.le hdw.le hp.1 hp.2

theorem jet_nonneg (i j k : ℕ) {u v w : ℝ}
    (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hw : 0 < w) :
    0 ≤ jet i j k u v w :=
  setIntegral_nonneg box_meas fun _ hp => term_nonneg 0 i j k hu hu1 hv hw hp.1 hp.2

theorem extra_nonneg (i j k : ℕ) {u v w : ℝ}
    (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hw : 0 < w) :
    0 ≤ extra i j k u v w :=
  setIntegral_nonneg box_meas fun _ hp => term_nonneg 1 i j k hu hu1 hv hw hp.1 hp.2

theorem extra_zero {u v w : ℝ}
    (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hw : 0 < w) :
    extra 0 0 0 u v w = phi u v w - v * jet 0 1 0 u v w - w * jet 0 0 1 u v w := by
  have h0 := jetTerm_integrable 0 0 0 0 hu hu1 hv hw
  have hv' := (jetTerm_integrable 0 0 1 0 hu hu1 hv hw).const_mul v
  have hw' := (jetTerm_integrable 0 0 0 1 hu hu1 hv hw).const_mul w
  have h01 : IntegrableOn (fun p : ℝ × ℝ =>
      jetTerm 0 0 0 0 u v w p.1 p.2 - v * jetTerm 0 0 1 0 u v w p.1 p.2) box := h0.sub hv'
  rw [← jet_zero, extra, jet, jet, jet, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub h0 hv', ← integral_sub h01 hw']
  apply setIntegral_congr_fun box_meas
  intro p hp
  have hN := denom_pos hv hw hp.1 hp.2
  simp only [jetTerm, Nat.zero_add, Nat.add_zero, Nat.factorial_zero, Nat.factorial_one,
    Nat.cast_one, pow_zero, pow_one, one_mul, mul_one, iteratedDeriv_zero]
  field_simp
  unfold denom
  ring

end ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop
