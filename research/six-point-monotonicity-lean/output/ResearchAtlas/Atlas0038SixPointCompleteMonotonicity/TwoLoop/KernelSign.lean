import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.Kernel
import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.KernelPositive
import ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop.Restriction

/-! Strict alternating signs of the two kernels for every ordered word. -/

namespace ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop

open Kernel

theorem value_strict (r i j k : ℕ) : Strict AlongAll (value r i j k) := by
  let F : ℕ × ℕ × ℕ → Pt → ℝ := fun n => value r n.1 n.2.1 n.2.2
  refine Signed.of_family (A := AlongAll) (P := (0 < ·)) F ?_ ?_ (i,j,k)
  · rintro ⟨l,m,n⟩ ⟨u,v,w⟩ hp
    change Reg u v w at hp
    exact integral_pos r l m n hp.u_pos hp.u_lt hp.v_pos hp.w_pos
  · rintro ⟨l,m,n⟩ a _
    cases a with
    | u =>
      refine ⟨(l+1,m,n), ?_⟩
      rintro ⟨u,v,w⟩ hp
      change Reg u v w at hp
      simpa only [F, Axis.coord, Axis.replace, zero_mul, neg_zero, sub_zero, neg_mul, one_mul] using
        value_curve r l m n (u := fun x => x) (v := fun _ => v) (w := fun _ => w)
          hp.u_pos hp.u_lt hp.v_pos hp.w_pos
          (hasDerivAt_id' u) (hasDerivAt_const u v) (hasDerivAt_const u w)
    | v =>
      refine ⟨(l,m+1,n), ?_⟩
      rintro ⟨u,v,w⟩ hp
      change Reg u v w at hp
      simpa only [F, Axis.coord, Axis.replace, zero_mul, neg_zero, sub_zero, zero_sub, one_mul] using
        value_curve r l m n (u := fun _ => u) (v := fun y => y) (w := fun _ => w)
          hp.u_pos hp.u_lt hp.v_pos hp.w_pos
          (hasDerivAt_const v u) (hasDerivAt_id' v) (hasDerivAt_const v w)
    | w =>
      refine ⟨(l,m,n+1), ?_⟩
      rintro ⟨u,v,w⟩ hp
      change Reg u v w at hp
      simpa only [F, Axis.coord, Axis.replace, zero_mul, neg_zero, sub_zero, zero_sub, one_mul] using
        value_curve r l m n (u := fun _ => u) (v := fun _ => v) (w := fun z => z)
          hp.u_pos hp.u_lt hp.v_pos hp.w_pos
          (hasDerivAt_const w u) (hasDerivAt_const w v) (hasDerivAt_id' w)

theorem jet_strict (i j k : ℕ) :
    Strict AlongAll (fun p => jet i j k p.1 p.2.1 p.2.2) := value_strict 0 i j k

theorem extra_strict (i j k : ℕ) :
    Strict AlongAll (fun p => extra i j k p.1 p.2.1 p.2.2) := value_strict 1 i j k

theorem phi_strict : Strict AlongAll (fun p => phi p.1 p.2.1 p.2.2) :=
  (jet_strict 0 0 0).congr fun _ _ => jet_zero _ _ _

end ResearchAtlas.Atlas0038SixPointCompleteMonotonicity.TwoLoop
