module

public import ThreeBody.ClosedLineups

/-! # A flat limit follows a regular collinear Newtonian fall -/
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

variable [ProperSpace E] {z : ℝ → Bundle E}
include D

lemma remains_flat (hf : M.Represents F) (hz : z 0 = origin Q)
    (H : OpenFlow (joint M F) safe T z) (hl : lineup Q) (ht : t ∈ Ico 0 T) :
    lineup (z t).1.1 := by
  have h₁ := (sheet_cont M).continuousAt.tendsto.comp (D.phase_limit hf hz H ht).fst_nhds
  have h₂ := (sheet_cont M).continuousAt.tendsto.comp D.start
  rw [line_iff]
  intro hu
  apply (Axis.positive M hu).not_ge
  refine le_trans (le_of_tendsto_of_tendsto h₁ h₂ ?_) (line_sheet M hl)
  filter_upwards [D.stop.eventually (lt_mem_nhds ht.2)] with i hi
  exact (Binary.area_decreases (D.motion i).toContact).antitoneOn
    (left_mem_Icc.mpr (D.motion i).time.le) ⟨ht.1,hi.le⟩ ht.1

theorem flat_fall (hl : lineup Q) (hs : Hill.positive s) :
    ∃ u : ℝ → State E, u 0 = (Q,0) ∧ distances (u T).1 = s ∧
      FlowPiece (field M) regular T u ∧ ∀ t ∈ Icc 0 T, lineup (u t).1 := by
  obtain ⟨F,hf⟩ := M.exists_euler
  obtain ⟨z,hz,H,_⟩ := D.joint_limit hf
  obtain ⟨u,hu,hw,he⟩ := D.extend_ordinary hf hz H hs
  have h0 : u 0 = (Q,0) := (hu (left_mem_Ico.mpr D.positive)).trans (congrArg Prod.fst hz)
  refine ⟨u,h0,he,hw,?_⟩
  have hi (t) (ht : t ∈ Ico 0 T) : lineup (u t).1 := by
    rw [hu ht]
    exact D.remains_flat hf hz H hl ht
  intro t ht
  rcases ht.2.eq_or_lt with h|h
  · subst t
    have hc := ((sheet_cont M).continuousAt.comp
      (hw T (right_mem_Icc.mpr D.positive.le)).2.continuousAt.fst).continuousWithinAt
        (s := Iio T)
    rw [line_iff]
    intro h
    apply (Axis.positive M h).not_ge
    apply le_of_tendsto hc
    filter_upwards [Ico_mem_nhdsLT D.positive] with v hv
    exact line_sheet M (hi v hv)
  exact hi t ⟨ht.1,h⟩

end Approach

end Edge

end ThreeBody.Release
