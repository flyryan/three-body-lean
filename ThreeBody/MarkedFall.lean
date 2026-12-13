module

public import ThreeBody.TracePole
public import ThreeBody.LineWindow

/-! # Regular Newtonian motions up to their first transverse focus -/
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

structure Marked (M : Masses) (h T : ℝ) (F : Gaps) (z : ℝ → State E)
    (R : ℝ → Form) : Prop where
  level : 0 < h
  frame : M.Represents F
  still : (z 0).2 = 0
  flow : FlowPiece (field M) regular T z
  supported : Brake.Support F.frame T (columns F z) R
  rest : Brake.Rest (columns F z)
  energy : (columns F z).h F.frame 0 = -h
  start : R 0 = ⟨0,0,0⟩
  pole : Tendsto (fun t => -(R t).tr) (𝓝[<] T) atTop

namespace Approach
variable [L.NeBot] (D : Approach M h Q T s L) [ProperSpace E]
include D

theorem marked (A : Axes E) (hf : M.Represents F) (hs : Hill.positive s) :
    ∃ (z : ℝ → State E) (R : ℝ → Form), Marked M h T F z R ∧
      (z 0).1 = Q ∧ distances (z T).1 = s := by
  obtain ⟨w,z,hz,H,hu,h₀,he,hw,hg,hr,hE⟩ := D.supported_joint hf hs
  exact ⟨w,_,⟨D.hh,hf,congrArg Prod.snd h₀,hw,hg,hr,hE,by rw [hz];rfl,
    D.trace_pole A hf hz H hu hw hg⟩,congrArg Prod.fst h₀,he⟩

end Approach

namespace Marked
variable {z w : ℝ → State E} {R B : ℝ → Form} (H : Marked M h T F z R)
include H

lemma time : 0 < T := H.supported.time

lemma before : (0:ℝ) ∈ Icc 0 T := left_mem_Icc.mpr H.time.le

lemma last : T ∈ Icc 0 T := right_mem_Icc.mpr H.time.le

lemma positive (ht : t ∈ Icc 0 T) : Hill.positive (distances (z t).1) :=
  (ordinary_iff _).mp (H.flow t ht).1

theorem no_crossing (G : Marked M h S F w B) (ht : t ∈ Ioc 0 T) (hr : r ∈ Ioc 0 S)
    (he : distances (z t).1 = distances (w r).1) :
    distances (z 0).1 = distances (w 0).1 := by
  have hm : Brake.Match (columns F z) t (columns F w) r :=
    (distances_eq.mp he).matching (q := fun t => (z t).1) (p := fun t => (w t).1) F
      (fun t => (z t).2) (fun t => (w t).2)
  have h := (H.supported.shorten ht.1 ht.2).history (G.supported.shorten hr.1 hr.2)
    H.rest G.rest hm (H.energy.trans G.energy.symm)
  exact distances_eq.mpr (distances_of_columns F (z 0).1 (w 0).1 h.2)

theorem inward (ht : t ∈ Icc 0 T) : (columns F z).radial t ≤ 0 := by
  have hi (u) (hu : u ∈ Ico 0 T) : (columns F z).radial u ≤ 0 :=
    (H.supported.radial_form _ hu).symm.trans_le (H.supported.nonpos _ hu _ _)
  rcases ht.2.eq_or_lt with he|he
  · subst t
    apply le_of_tendsto ((H.supported.radial_deriv H.last).continuousAt.continuousWithinAt
      (s := Iio T))
    filter_upwards [Ico_mem_nhdsLT H.time] with t h using hi t h
  exact hi _ ⟨ht.1,he⟩

end Marked

end Edge

end ThreeBody.Release
