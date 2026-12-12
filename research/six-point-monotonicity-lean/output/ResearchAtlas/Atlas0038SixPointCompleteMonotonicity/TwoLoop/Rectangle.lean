import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.Basic
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Flux through the open square

For each component, the first argument is the normal coordinate and the second
argument runs along the edge. Only the **sum** of the normal derivatives needs
to be integrable. We apply the closed-rectangle divergence theorem strictly
inside the square and pass to the limit using interior bounds for the traces.
-/

noncomputable section

namespace ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop

open Set Filter MeasureTheory
open scoped Topology

/-- Traces and a common integrable majorant for a component on parallel slices. -/
structure EdgeData (F : ℝ → ℝ → ℝ) (f₀ f₁ : ℝ → ℝ) : Prop where
  diff : ∀ p ∈ box, DifferentiableAt ℝ (fun p : ℝ × ℝ => F p.1 p.2) p
  lower : ∀ t ∈ Ioo (0 : ℝ) 1, Tendsto (fun x => F x t) (𝓝[>] 0) (𝓝 (f₀ t))
  upper : ∀ t ∈ Ioo (0 : ℝ) 1, Tendsto (fun x => F x t) (𝓝[<] 1) (𝓝 (f₁ t))
  bound : ∃ g : ℝ → ℝ, IntegrableOn g (Ioo 0 1) ∧
    ∀ x ∈ Ioo 0 1, ∀ t ∈ Ioo 0 1, |F x t| ≤ g t

variable {F G : ℝ → ℝ → ℝ} {f₀ f₁ g₀ g₁ : ℝ → ℝ} {D : ℝ × ℝ → ℝ}

theorem EdgeData.neg (h : EdgeData F f₀ f₁) :
    EdgeData (fun x t => -F x t) (fun t => -f₀ t) (fun t => -f₁ t) := by
  obtain ⟨g, hg, hb⟩ := h.bound
  refine ⟨fun p hp => (h.diff p hp).neg, fun t ht => (h.lower t ht).neg,
    fun t ht => (h.upper t ht).neg, g, hg, ?_⟩
  intro x hx t ht
  simpa only [abs_neg] using hb x hx t ht

/-- Dominated convergence on expanding measurable regions. Every point of the
limiting region must eventually belong to every sufficiently small cut. -/
private theorem integral_on_cut_tendsto {α : Type*} [MeasureSpace α]
    {s : Set α} {cut : ℝ → Set α} {A : ℝ → α → ℝ} {f g : α → ℝ}
    (hs : MeasurableSet s) (hc : ∀ r, MeasurableSet (cut r))
    (hsub : ∀ᶠ r in 𝓝[>] (0 : ℝ), cut r ⊆ s)
    (hmem : ∀ x ∈ s, ∀ᶠ r in 𝓝[>] (0 : ℝ), x ∈ cut r)
    (hmeas : ∀ᶠ r in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (A r) (volume.restrict s))
    (hg : IntegrableOn g s)
    (hb : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x ∈ s, |A r x| ≤ g x)
    (hlim : ∀ x ∈ s, Tendsto (fun r => A r x) (𝓝[>] 0) (𝓝 (f x))) :
    Tendsto (fun r => ∫ x in cut r, A r x) (𝓝[>] 0) (𝓝 (∫ x in s, f x)) := by
  have ht : Tendsto (fun r => ∫ x in s, (cut r).indicator (A r) x) (𝓝[>] 0)
      (𝓝 (∫ x in s, f x)) := by
    refine tendsto_integral_filter_of_dominated_convergence g ?_ ?_ hg ?_
    · exact hmeas.mono fun r hr => hr.indicator (hc r)
    · filter_upwards [hb] with r hr
      filter_upwards [ae_restrict_mem hs] with x hx
      exact (norm_indicator_le_norm_self (A r) x).trans (by rw [Real.norm_eq_abs]; exact hr x hx)
    · filter_upwards [ae_restrict_mem hs] with x hx
      exact (hlim x hx).congr' ((hmem x hx).mono fun r hr => (indicator_of_mem hr (A r)).symm)
  refine ht.congr' ?_
  filter_upwards [hsub] with r hr
  rw [setIntegral_indicator (hc r), inter_eq_self_of_subset_right hr]

private theorem mem_cut_eventually {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), t ∈ Ioc r (1-r) := by
  filter_upwards [Ioo_mem_nhdsGT ht.1, Ioo_mem_nhdsGT (sub_pos.mpr ht.2)] with r hr hr'
  exact ⟨hr.2, by linarith [hr'.2]⟩

private theorem edge_tendsto (h : EdgeData F f₀ f₁) {c f : ℝ → ℝ}
    (hc : ∀ᶠ r in 𝓝[>] (0 : ℝ), c r ∈ Ioo 0 1)
    (hlim : ∀ t ∈ Ioo (0 : ℝ) 1, Tendsto (fun r => F (c r) t) (𝓝[>] 0) (𝓝 (f t))) :
    Tendsto (fun r => ∫ t in r..(1-r), F (c r) t)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in Ioo 0 1, f t)) := by
  obtain ⟨g, hg, hb⟩ := h.bound
  have ht : Tendsto (fun r => ∫ t in Ioc r (1-r), F (c r) t)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in Ioo 0 1, f t)) := by
    refine integral_on_cut_tendsto measurableSet_Ioo (fun _ => measurableSet_Ioc) ?_
      (fun _ ht => mem_cut_eventually ht) ?_ hg (hc.mono fun r hr => hb _ hr) hlim
    · filter_upwards [self_mem_nhdsWithin] with r hr
      intro t ht
      have hpos : 0 < r := hr
      exact ⟨hpos.trans ht.1, by linarith [ht.2]⟩
    · filter_upwards [hc] with r hr
      have hcont : ContinuousOn (F (c r)) (Ioo 0 1) := by
        intro t ht
        have hmap : ContinuousAt (fun s : ℝ => (c r,s)) t :=
          continuousAt_const.prodMk continuousAt_id
        exact ((h.diff (c r,t) ⟨hr, ht⟩).continuousAt.comp hmap).continuousWithinAt
      exact hcont.aestronglyMeasurable measurableSet_Ioo
  refine ht.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1/2 by norm_num)] with r hr
  exact (intervalIntegral.integral_of_le (show r ≤ 1-r by linarith [hr.2])).symm

private theorem EdgeData.lower_tendsto (h : EdgeData F f₀ f₁) :
    Tendsto (fun r => ∫ t in r..(1-r), F r t)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in Ioo 0 1, f₀ t)) :=
  edge_tendsto h (c := id) (Ioo_mem_nhdsGT zero_lt_one) h.lower

private theorem EdgeData.upper_tendsto (h : EdgeData F f₀ f₁) :
    Tendsto (fun r => ∫ t in r..(1-r), F (1-r) t)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in Ioo 0 1, f₁ t)) := by
  have hc : ∀ᶠ r in 𝓝[>] (0 : ℝ), 1 - r ∈ Ioo 0 1 := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with r hr
    exact ⟨sub_pos.mpr hr.2, sub_lt_self _ hr.1⟩
  have hs : Tendsto (fun r => 1-r) (𝓝[>] (0 : ℝ)) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, hc.mono fun _ hr => hr.2⟩
    simpa only [ContinuousWithinAt, sub_zero] using
      (show ContinuousAt (fun r : ℝ => 1-r) 0 from continuousAt_const.sub continuousAt_id).continuousWithinAt
        (s := Ioi 0)
  exact edge_tendsto h hc fun t ht => (h.upper t ht).comp hs

private theorem body_tendsto (hD : IntegrableOn D box) :
    Tendsto (fun r => ∫ p in Icc (r,r) (1-r,1-r), D p)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ p in box, D p)) := by
  refine integral_on_cut_tendsto (measurableSet_Ioo.prod measurableSet_Ioo)
    (fun _ => measurableSet_Icc) ?_ ?_ (Eventually.of_forall fun _ => hD.aestronglyMeasurable)
    hD.norm (Eventually.of_forall fun _ _ _ => le_of_eq (Real.norm_eq_abs _).symm)
    (fun _ _ => tendsto_const_nhds)
  · filter_upwards [self_mem_nhdsWithin] with r hr
    rw [Icc_prod_eq]
    have hpos : 0 < r := hr
    have hsub : Icc r (1-r) ⊆ Ioo 0 1 :=
      fun _ ht => ⟨hpos.trans_le ht.1, ht.2.trans_lt (sub_lt_self _ hpos)⟩
    exact Set.prod_mono hsub hsub
  · intro p hp
    filter_upwards [mem_cut_eventually hp.1, mem_cut_eventually hp.2] with r h₁ h₂
    rw [Icc_prod_eq]
    exact ⟨Ioc_subset_Icc_self h₁, Ioc_subset_Icc_self h₂⟩

/-- Use the coordinate derivatives supplied in the integrand identity to identify
the divergence in Mathlib's Fréchet-derivative formulation. -/
private theorem divergence_on_cut (hF : EdgeData F f₀ f₁) (hG : EdgeData G g₀ g₁)
    (hD : IntegrableOn D box)
    (hder : ∀ a ∈ Ioo (0 : ℝ) 1, ∀ b ∈ Ioo (0 : ℝ) 1,
      ∃ d e : ℝ, HasDerivAt (fun x => F x b) d a ∧ HasDerivAt (fun y => G y a) e b ∧
        d + e = D (a,b))
    {r : ℝ} (hr : 0 < r) (hr' : r < 1/2) :
    (∫ p in Icc (r,r) (1-r,1-r), D p) =
      ((∫ t in r..(1-r), F (1-r) t) - ∫ t in r..(1-r), F r t) +
      ((∫ t in r..(1-r), G (1-r) t) - ∫ t in r..(1-r), G r t) := by
  let f : ℝ × ℝ → ℝ := fun p => F p.1 p.2
  let g : ℝ × ℝ → ℝ := fun p => G p.2 p.1
  have hsub : Icc (r,r) (1-r,1-r) ⊆ box := by
    rw [Icc_prod_eq]
    have h : Icc r (1-r) ⊆ Ioo 0 1 :=
      fun _ ht => ⟨hr.trans_le ht.1, ht.2.trans_lt (sub_lt_self _ hr)⟩
    exact Set.prod_mono h h
  have hopen : Ioo r (1-r) ×ˢ Ioo r (1-r) ⊆ box :=
    (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self).trans
      (by rw [Icc_prod_Icc]; exact hsub)
  have hdg : ∀ p ∈ box, DifferentiableAt ℝ g p := by
    intro p hp
    have hswap : DifferentiableAt ℝ (fun q : ℝ × ℝ => (q.2,q.1)) p := by fun_prop
    exact (hG.diff (p.2,p.1) ⟨hp.2,hp.1⟩).comp p hswap
  have heq : EqOn D (fun p => fderiv ℝ f p (1,0) + fderiv ℝ g p (0,1))
      (Icc (r,r) (1-r,1-r)) := by
    rintro ⟨a,b⟩ hp
    have hh := hsub hp
    obtain ⟨d,e,hd,he,hde⟩ := hder a hh.1 b hh.2
    have hd' : HasDerivAt (fun x => F x b) (fderiv ℝ f (a,b) (1,0)) a :=
      HasFDerivAt.comp_hasDerivAt (l := f) (l' := fderiv ℝ f (a,b)) (f := fun x => (x,b)) a
        (hF.diff (a,b) hh).hasFDerivAt
        ((hasDerivAt_id' a).prodMk (hasDerivAt_const a b))
    have he' : HasDerivAt (fun y => G y a) (fderiv ℝ g (a,b) (0,1)) b :=
      HasFDerivAt.comp_hasDerivAt (l := g) (l' := fderiv ℝ g (a,b)) (f := fun y => (a,y)) b
        (hdg (a,b) hh).hasFDerivAt
        ((hasDerivAt_const b a).prodMk (hasDerivAt_id' b))
    exact hde.symm.trans (congrArg₂ (· + ·) (hd.unique hd') (he.unique he'))
  have hle : r ≤ 1-r := by linarith
  rw [setIntegral_congr_fun measurableSet_Icc heq,
      integral_divergence_prod_Icc_of_hasFDerivAt_of_le f g (fderiv ℝ f) (fderiv ℝ g)
        (r,r) (1-r,1-r) ⟨hle,hle⟩
        (fun p hp => (hF.diff p (hsub hp)).continuousAt.continuousWithinAt)
        (fun p hp => (hdg p (hsub hp)).continuousAt.continuousWithinAt)
        (fun p hp => (hF.diff p (hopen hp)).hasFDerivAt)
        (fun p hp => (hdg p (hopen hp)).hasFDerivAt)
        ((hD.mono_set hsub).congr_fun heq measurableSet_Icc)]
  dsimp only [f, g]
  rw [add_sub_assoc, add_comm]

/-- An open-square divergence formula with dominated traces. The normal component
at the top and bottom is `G b a`, with the two coordinates interchanged. -/
theorem integral_divergence_box (hF : EdgeData F f₀ f₁) (hG : EdgeData G g₀ g₁)
    (hD : IntegrableOn D box)
    (hder : ∀ a ∈ Ioo (0 : ℝ) 1, ∀ b ∈ Ioo (0 : ℝ) 1,
      ∃ d e : ℝ, HasDerivAt (fun x => F x b) d a ∧ HasDerivAt (fun y => G y a) e b ∧
        d + e = D (a,b)) :
    (∫ p in box, D p) =
      ((∫ t in Ioo 0 1, f₁ t) - ∫ t in Ioo 0 1, f₀ t) +
      ((∫ t in Ioo 0 1, g₁ t) - ∫ t in Ioo 0 1, g₀ t) := by
  refine tendsto_nhds_unique_of_eventuallyEq (body_tendsto hD)
    ((hF.upper_tendsto.sub hF.lower_tendsto).add (hG.upper_tendsto.sub hG.lower_tendsto)) ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1/2 by norm_num)] with r hr
  exact divergence_on_cut hF hG hD hder hr.1 hr.2

end ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop
