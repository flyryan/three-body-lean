module

public import ThreeBody.EdgeClock

/-! # The limiting lineup is uniquely recovered from the open trajectory -/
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

variable {z : ℝ → Bundle E}

omit [L.NeBot] in
lemma phase_limit [CompleteSpace E] (hf : M.Represents F) (hz : z 0 = origin Q)
    (H : OpenFlow (joint M F) safe T z) (ht : t ∈ Ico 0 T) :
    Tendsto (fun i => phase (D.q i) (D.v i) t) L (𝓝 (z t).1) := by
  have hx := (H.prefix ht.2).limit ht.1 (joint_smooth M F) safe_near
    (by rw [hz];exact D.source_limit F) (D.before_end hf ht.2)
  apply hx.fst_nhds.congr
  intro i
  simp only [path,record_at M F _ _ ht.1,pair]

include D

theorem end_gap [ProperSpace E] (hf : M.Represents F) (hz : z 0 = origin Q)
    (H : OpenFlow (joint M F) safe T z) (ht : t ∈ Ico 0 T) :
    dist (distances (z t).1.1) s ^ 2 ≤ (T-t)*lengthCost M h := by
  have hc := distances_cont.continuousAt.tendsto.comp (D.phase_limit hf hz H ht).fst_nhds
  apply le_of_tendsto_of_tendsto ((hc.dist D.arrival).pow 2)
    ((D.stop.sub_const t).mul_const (lengthCost M h))
  filter_upwards [D.stop.eventually (lt_mem_nhds ht.2)] with i hi
  exact (D.motion i).toContact.final_lengths D.hh (D.level i) ⟨ht.1,hi.le⟩

theorem reading [ProperSpace E] (hf : M.Represents F) (hz : z 0 = origin Q)
    (H : OpenFlow (joint M F) safe T z) :
    Tendsto (fun t => distances (z t).1.1) (𝓝[<] T) (𝓝 s) := by
  have hi : Tendsto id (𝓝[<] T) (𝓝 T) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hc := (hi.const_sub T).mul_const (lengthCost M h)
  rw [sub_self,zero_mul] at hc
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [Ico_mem_nhdsLT D.positive,hc.eventually (gt_mem_nhds (pow_pos he 2))]
    with t ht hb
  exact lt_of_pow_lt_pow_left₀ 2 he.le ((D.end_gap hf hz H ht).trans_lt hb)

theorem same_record [ProperSpace E] {κ : Type*} {K : Filter κ} [K.NeBot]
    (G : Approach M h Q S u K) : T = S ∧ s = u := by
  obtain rfl := D.same_time G
  obtain ⟨F,hf⟩ := M.exists_euler
  obtain ⟨z,hz,H,_⟩ := D.joint_limit hf
  exact ⟨rfl,tendsto_nhds_unique (D.reading hf hz H) (G.reading hf hz H)⟩

end Approach

end Edge

end ThreeBody.Release
