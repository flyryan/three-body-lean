module

public import ThreeBody.EdgePass

/-! # Newtonian support and energy of every ordinary boundary record -/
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

open Sundman

def columns (F : Gaps) (z : ℝ → State E) :=
  massColumns F (fun t => (z t).1) (fun t => (z t).2)

lemma columns_flow {z : ℝ → State E} (hf : M.Represents F)
    (hz : FlowPiece (field M) regular T z) (ht : t ∈ Icc 0 T) :
    Dynamics F.frame 0 1 (columns F z) t := by
  have hv := F.project_deriv (hz t ht).2.fst
  have hw : HasDerivAt (fun t => (z t).2) (M.accel (z t).1) t := (hz t ht).2.snd
  have ha := F.project_deriv hw
  rw [M.project_accel hf] at ha
  have hg : ordinary (z t).1 := (hz t ht).1
  refine ⟨Variational.safe_zero (regular_columns F hg),hv.fst,hv.snd,?_,?_⟩
  · rw [F.frame.matrix_zero]
    exact ha.fst
  rw [F.frame.matrix_zero]
  exact ha.snd

namespace Approach
variable [L.NeBot] (D : Approach M h Q T s L) [ProperSpace E]
include D

theorem supported_joint (hf : M.Represents F) (hs : Hill.positive s) :
    ∃ (u : ℝ → State E) (z : ℝ → Bundle E),
      z 0 = origin Q ∧ OpenFlow (joint M F) safe T z ∧
      EqOn u (fun t => (z t).1) (Ico 0 T) ∧
      u 0 = (Q,0) ∧ distances (u T).1 = s ∧ FlowPiece (field M) regular T u ∧
      Brake.Support F.frame T (columns F u) (fun t => decodeR (z t).2) ∧ Brake.Rest (columns F u) ∧
      (columns F u).h F.frame 0 = -h := by
  obtain ⟨z,hz,H,hl⟩ := D.joint_limit hf
  obtain ⟨u,hu,hw,he⟩ := D.extend_ordinary hf hz H hs
  have h0 : u 0 = (Q,0) := (hu (left_mem_Ico.mpr D.positive)).trans (congrArg Prod.fst hz)
  have hr : Brake.Rest (columns F u) := by
    simp [Brake.Rest,columns,massColumns,h0,Gaps.project,Gaps.x,Gaps.y,leftGap,rightGap]
  refine ⟨u,z,hz,H,hu,h0,he,hw,?_,hr,?_⟩
  · refine ⟨D.positive,fun _ ht => columns_flow hf hw ht,
      fun t ht => regular_columns F (hw t ht).1,?_,?_,?_,?_⟩
    · intro t ht
      have hd := (H t ht).2.snd
      simp only [columns,massColumns,hu ht]
      exact ⟨hd.fst,hd.snd.fst,hd.snd.snd⟩
    · intro t ht
      simp only [columns,massColumns,Path.radial,hu ht]
      exact D.match_radial hf ht.1 (hl t ht) ht.2
    · exact fun t ht x y => (D.comparison_bounds hf ht.1 (hl t ht) ht.2 x y).2
    exact fun t ht x y => (D.comparison_bounds hf ht.1 (hl t ht) ht.2 x y).1
  rw [hr.binding,← D.ordinary_start.2,M.binding_eq hf Q]
  simp only [columns,massColumns,h0]

theorem supported (hf : M.Represents F) (hs : Hill.positive s) :
    ∃ (u : ℝ → State E) (R : ℝ → Form),
      u 0 = (Q,0) ∧ distances (u T).1 = s ∧ FlowPiece (field M) regular T u ∧
      Brake.Support F.frame T (columns F u) R ∧ Brake.Rest (columns F u) ∧
      (columns F u).h F.frame 0 = -h := by
  obtain ⟨u,z,_,_,_,h₀,he,hw,hg,hr,hE⟩ := D.supported_joint hf hs
  exact ⟨u,_,h₀,he,hw,hg,hr,hE⟩

end Approach

end Edge

end ThreeBody.Release
