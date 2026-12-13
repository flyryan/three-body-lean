module

public import ThreeBody.EndClearance

/-! # The limiting Newtonian state extends smoothly through an ordinary last frame -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

variable {h d a b c k g : ℝ}

namespace Edge
open Metric Topology
variable {ι : Type*} {L : Filter ι} {s u : Triple} {X : Domain E M h}

namespace Approach
variable [L.NeBot] (D : Approach M h Q T s L)

variable {z : ℝ → Bundle E} [ProperSpace E]
include D

lemma separated_phase (hf : M.Represents F) (hz : z 0 = origin Q)
    (H : OpenFlow (joint M F) safe T z) (ht : t ∈ Ico 0 T)
    (hd : 0 < d) (hd' : d < leastSide (distances (z t).1.1)) :
    (z t).1 ∈ safeSet E d (stateCap M h (‖Q‖+1) d) := by
  have hc := D.phase_limit hf hz H ht
  have hw := (least_cont.comp distances_cont).continuousAt.tendsto.comp hc.fst_nhds
  apply (safe_compact _ _).isClosed.mem_of_tendsto hc
  filter_upwards [D.stop.eventually (lt_mem_nhds ht.2),
    hw.eventually (lt_mem_nhds hd'),D.start.norm.eventually (gt_mem_nhds (lt_add_one _))]
      with i hi hs hq
  exact in_pool (D.motion i).toContact D.hh (D.level i) hq.le ⟨ht.1,hi⟩ hd
    ((separated_iff _ _).mp hs.le)

theorem extend_ordinary (hf : M.Represents F) (hz : z 0 = origin Q)
    (H : OpenFlow (joint M F) safe T z) (hs : Hill.positive s) :
    ∃ w : ℝ → State E, EqOn w (fun t => (z t).1) (Ico 0 T) ∧
      FlowPiece (field M) regular T w ∧ distances (w T).1 = s := by
  have hc (r) (hr : r ∈ Ico 0 T) := (H r hr).2.continuousAt
  have hl := D.reading hf hz H
  obtain ⟨d,hd,hg⟩ := full_clearance D.positive
    (fun r hr => distances_cont.continuousAt.comp (hc r hr).fst.fst)
    (fun r hr => (ordinary_iff _).mp (H r hr).1) hl hs
  have ha : OpenFlow (field M) regular T (fun t => (z t).1) :=
    fun _ ht => ⟨(H _ ht).1,(H _ ht).2.fst⟩
  obtain ⟨w,hw,hp⟩ := extend_until D.positive
    (fun _ hr => field_regular M hr) (fun _ hr => regular_near hr) ha
    (safe_compact _ _) (fun _ hu => safe_regular hd hu)
    (fun r hr => D.separated_phase hf hz H hr hd (hg r hr))
  refine ⟨w,hw,hp,?_⟩
  have ht : ContinuousOn w (Icc 0 T) :=
    fun _ hu => (hp _ hu).2.continuousAt.continuousWithinAt
  apply tendsto_nhds_unique (distances_cont.continuousAt.tendsto.comp
    (end_tendsto D.positive ht).fst_nhds)
  apply hl.congr'
  filter_upwards [Ico_mem_nhdsLT D.positive] with r hr
  exact congrArg (fun x => distances x.1) (hw hr).symm

end Approach

end Edge

end ThreeBody.Release
