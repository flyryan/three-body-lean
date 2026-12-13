module

public import ThreeBody.Approaching

/-! # The limiting time is exactly the lifetime of the joint Newton and Riccati equations -/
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

/-- The admissible time test uses only the masses, a choice of mass
coordinates and the starting positions. Flat starts are allowed. -/
def survives (M : Masses) (F : Gaps) (Q : Bodies E) (t : ℝ) :=
  ∃ z : ℝ → Bundle E, z 0 = origin Q ∧ FlowPiece (joint M F) safe t z

lemma survives.longer [CompleteSpace E] (H : survives M F Q t) (ht : 0 ≤ t) :
    ∃ b > t, survives M F Q b := by
  obtain ⟨z,hz,H⟩ := H
  have hp := (H t (right_mem_Icc.mpr ht)).1
  obtain ⟨d,hd,hd'⟩ := flow_near (joint_smooth M F _ hp) (safe_near _ hp)
  obtain ⟨w,hw,G⟩ := hd'.self_of_nhds
  exact ⟨t+d,lt_add_of_pos_right _ hd,splice z w t,(before z w ht).trans hz,
    H.link (by rw [add_sub_cancel_left];exact G) hw⟩

namespace Approach
variable [L.NeBot] (D : Approach M h Q T s L)

theorem joint_limit [ProperSpace E] (hf : M.Represents F) :
    ∃ z : ℝ → Bundle E, z 0 = origin Q ∧ OpenFlow (joint M F) safe T z ∧
      ∀ t ∈ Ico 0 T, Tendsto (fun i => D.path F i t) L (𝓝 (z t)) :=
  compact_open_flow D.positive (joint_smooth M F) safe_near (D.source_limit F)
    (fun _ ht => D.before_end hf ht.2) (fun _ ht => D.compact_prefix hf ht)

include D

lemma no_extension [CompleteSpace E] (hf : M.Represents F) (ht : 0 ≤ t)
    (H : survives M F Q t) : t ≤ T := by
  obtain ⟨z,hz,H⟩ := H
  have hw := H.tracked ht (joint_smooth M F) safe_near (fun _ => True)
    (Eventually.of_forall fun _ => trivial)
  have hc := origin_cont.continuousAt.tendsto.comp D.start
  rw [hz] at hw
  apply ge_of_tendsto D.stop
  filter_upwards [hc.eventually hw] with i hi
  obtain ⟨w,he,G,_⟩ := hi
  exact (stops (D.motion i) hf he G).le

theorem lifetime [ProperSpace E] (hf : M.Represents F) (ht : 0 ≤ t) :
    survives M F Q t ↔ t < T := by
  constructor
  · intro hw
    obtain ⟨b,hb,hg⟩ := hw.longer ht
    exact hb.trans_le (D.no_extension hf (ht.trans hb.le) hg)
  intro hh
  obtain ⟨z,hz,H,_⟩ := D.joint_limit hf
  exact ⟨z,hz,H.prefix hh⟩

theorem same_time [ProperSpace E] {κ : Type*} {K : Filter κ} [K.NeBot]
    (G : Approach M h Q S u K) : T = S := by
  obtain ⟨F,hf⟩ := M.exists_euler
  apply le_antisymm <;> apply le_of_not_gt
  · intro ht
    exact (lt_irrefl S) ((G.lifetime hf G.positive.le).mp ((D.lifetime hf G.positive.le).mpr ht))
  intro ht
  exact (lt_irrefl T) ((D.lifetime hf D.positive.le).mp ((G.lifetime hf D.positive.le).mpr ht))

end Approach

end Edge

end ThreeBody.Release
