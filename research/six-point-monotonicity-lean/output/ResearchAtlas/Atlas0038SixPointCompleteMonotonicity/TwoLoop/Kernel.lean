import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.KernelDifferential

/-!
# Differentiation under the hexagon integral

The signed integrals form closed families for both the primary kernel
in (2) and the auxiliary one in (7). Their Fréchet derivative at every
order is computed before specializing to coordinate lines and the flow.
-/

noncomputable section

namespace ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop

open Set Real Filter MeasureTheory
open scoped Topology

namespace Kernel

def term (r i j k : ℕ) (x : ℝ × ℝ × ℝ) (p : ℝ × ℝ) : ℝ :=
  jetTerm r i j k x.1 x.2.1 x.2.2 p.1 p.2

def value (r i j k : ℕ) (x : ℝ × ℝ × ℝ) : ℝ :=
  ∫ p in box, term r i j k x p

theorem value_deriv (r i j k : ℕ) {u v w : ℝ}
    (hu : 0 < u) (hu1 : u < 1) (hv : 0 < v) (hw : 0 < w) :
    HasFDerivAt (value r i j k)
      (lin (value r (i+1) j k (u,v,w)) (value r i (j+1) k (u,v,w))
        (value r i j (k+1) (u,v,w))) (u,v,w) := by
  obtain ⟨d, hd, hdu, hdu1, hdv, hdw⟩ := local_size hu hu1 hv hw
  let s := Ioo d (1-d) ×ˢ Ioi d ×ˢ Ioi d
  have hs : s ∈ 𝓝 (u,v,w) :=
    prod_mem_nhds_iff.mpr ⟨Ioo_mem_nhds hdu hdu1,
      prod_mem_nhds_iff.mpr ⟨Ioi_mem_nhds hdv, Ioi_mem_nhds hdw⟩⟩
  let df := fun (x : ℝ × ℝ × ℝ) (p : ℝ × ℝ) =>
    lin (term r (i+1) j k x p) (term r i (j+1) k x p) (term r i j (k+1) x p)
  let C := boundConst r (i+1) j k d + boundConst r i (j+1) k d + boundConst r i j (k+1) d
  have ht (l m n : ℕ) : Integrable (term r l m n (u,v,w)) (volume.restrict box) :=
    jetTerm_integrable r l m n hu hu1 hv hw
  have hx := ht (i+1) j k
  have hy := ht i (j+1) k
  have hz := ht i j (k+1)
  unfold value
  rw [← integral_lin hx hy hz]
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := term r i j k) (F' := df) hs ?_ (ht i j k)
    (lin_integrable hx hy hz).aestronglyMeasurable ?_ (major_integrable.const_mul C) ?_
  · filter_upwards [hs] with x hx'
    exact (term_continuous r i j k (hd.trans hx'.1.1) (hd.trans hx'.2.1)
      (hd.trans hx'.2.2)).aestronglyMeasurable box_meas
  · filter_upwards [ae_restrict_mem box_meas] with p hp
    intro x hx'
    have hb (l m n : ℕ) : ‖term r l m n x p‖ ≤ boundConst r l m n d * major p.1 p.2 :=
      term_bound r l m n hd hx'.1.1.le hx'.1.2.le
        (le_of_lt hx'.2.1) (le_of_lt hx'.2.2) hp.1 hp.2
    exact (norm_lin_le _ _ _).trans ((add_le_add (add_le_add
      (hb (i+1) j k) (hb i (j+1) k)) (hb i j (k+1))).trans_eq
        (by simp only [C, add_mul]))
  · filter_upwards [ae_restrict_mem box_meas] with p hp
    intro x hx'
    exact term_deriv r i j k (hd.trans hx'.1.1) (hd.trans hx'.2.1) (hd.trans hx'.2.2) hp.1 hp.2

theorem value_curve (r i j k : ℕ) {u v w : ℝ → ℝ} {x du dv dw : ℝ}
    (hu : 0 < u x) (hu1 : u x < 1) (hv : 0 < v x) (hw : 0 < w x)
    (hdu : HasDerivAt u du x) (hdv : HasDerivAt v dv x) (hdw : HasDerivAt w dw x) :
    HasDerivAt (fun t => value r i j k (u t, v t, w t))
      (-du * value r (i+1) j k (u x, v x, w x) - dv * value r i (j+1) k (u x, v x, w x) -
        dw * value r i j (k+1) (u x, v x, w x)) x := by
  have h := (value_deriv r i j k hu hu1 hv hw).comp_hasDerivAt x
    (f := fun y => (u y, v y, w y)) (hdu.prodMk (hdv.prodMk hdw))
  refine h.congr_deriv ?_
  rw [lin_apply]
  dsimp only
  ring

end Kernel

/-- Signed derivative recurrence for (2), including the direction of the flow in (3). -/
theorem jet_hasDerivAt (i j k : ℕ) {u v w : ℝ → ℝ} {x du dv dw : ℝ}
    (hu : 0 < u x) (hu1 : u x < 1) (hv : 0 < v x) (hw : 0 < w x)
    (hdu : HasDerivAt u du x) (hdv : HasDerivAt v dv x) (hdw : HasDerivAt w dw x) :
    HasDerivAt (fun t => jet i j k (u t) (v t) (w t))
      (-du * jet (i+1) j k (u x) (v x) (w x) - dv * jet i (j+1) k (u x) (v x) (w x) -
        dw * jet i j (k+1) (u x) (v x) (w x)) x :=
  Kernel.value_curve 0 i j k hu hu1 hv hw hdu hdv hdw

/-- Signed derivative recurrence for the auxiliary kernel of (7). -/
theorem extra_hasDerivAt (i j k : ℕ) {u v w : ℝ → ℝ} {x du dv dw : ℝ}
    (hu : 0 < u x) (hu1 : u x < 1) (hv : 0 < v x) (hw : 0 < w x)
    (hdu : HasDerivAt u du x) (hdv : HasDerivAt v dv x) (hdw : HasDerivAt w dw x) :
    HasDerivAt (fun t => extra i j k (u t) (v t) (w t))
      (-du * extra (i+1) j k (u x) (v x) (w x) - dv * extra i (j+1) k (u x) (v x) (w x) -
        dw * extra i j (k+1) (u x) (v x) (w x)) x :=
  Kernel.value_curve 1 i j k hu hu1 hv hw hdu hdv hdw

end ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop
