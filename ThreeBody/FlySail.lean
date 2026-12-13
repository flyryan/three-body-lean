module

public import ThreeBody.FlyGrowth

/-! # From an open finite flight condition to one full end of the orbit -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.Escape.Lift
variable {T S t r a b c d e k u : ℝ}

structure Sails (d : ℝ) (z : ℝ → Phase) : Prop where
  future : Future z
  chamber : ∀ t ≥ 0, near d (z t)
  leave : ∃ S > 0, Leaving (z S)

variable {p : Phase} {z : ℝ → Phase} {R : ℝ}

theorem embark (hd : 0 < d) (hR : 10000 ≤ R) (hm : 200 < d * R)
    (hc : crosses d R p) (he : energy p < -1/30) (hf : defect p = 1) :
    ∃ z, z 0 = p ∧ Sails d z := by
  obtain ⟨T,hT,x,hx,H,hn,ha⟩ := hc
  subst p
  have ht := right_mem_Icc.mpr hT.le
  have G : Leaving (x T) := ⟨hR.trans ha.1.le,ha.2.1,ha.2.2,
    (H.energy_eq ht).trans_lt he,(H.defect_eq ht).trans hf⟩
  obtain ⟨w,hw,W⟩ := G.extends_forever
  have Gw : Leaving (w 0) := hw.symm ▸ G
  have hy : 200 < d*height (w 0) := by
    rw [hw]; exact hm.trans (mul_lt_mul_of_pos_left ha.1 hd)
  refine ⟨splice x w T,before _ _ hT.le,?_,?_,T,hT,?_⟩
  · intro t h
    exact FlowPiece.link (r := t) H (W.part (t-T)) hw t (right_mem_Icc.mpr h)
  · intro t h
    rcases le_total t T with hi|hi
    · rw [before x w hi]; exact hn _ ⟨h,hi⟩
    rw [after hw hi]
    exact (W.part (t-T)).confined Gw (right_mem_Icc.mpr (sub_nonneg.mpr hi)) hd hy
  rw [before x w le_rfl]
  exact G

lemma Future.rest (H : Future z) (hs : 0 ≤ S) : Future (fun t => z (S+t)) := by
  intro t ht
  obtain ⟨hp,hd⟩ := H _ (add_nonneg hs ht)
  refine ⟨hp,?_⟩
  simpa only [Function.comp_def,one_smul] using hd.scomp t ((hasDerivAt_id' t).const_add S)

namespace Sails
variable (H : Sails d z)
include H

lemma tail : ∃ S > 0, ∃ w : ℝ → Phase, Future w ∧ Leaving (w 0) ∧
    ∀ t, w t = z (S+t) := by
  obtain ⟨S,hs,hh⟩ := H.leave
  exact ⟨S,hs,_,H.future.rest hs.le,by simpa using hh,fun _ => rfl⟩

theorem bounded : ∃ L, ∀ t ≥ 0, length (z t) ≤ L := by
  obtain ⟨S,hs,w,W,G,hw⟩ := H.tail
  have hc : ContinuousOn (length ∘ z) (Icc 0 S) :=
    fun _ hi => ((H.future.part S).dl hi).continuousAt.continuousWithinAt
  obtain ⟨L,hL⟩ := (isCompact_Icc.image_of_continuousOn hc).bddAbove
  refine ⟨max L 100,fun t ht => ?_⟩
  rcases le_total t S with h|h
  · exact le_max_of_le_left (hL (mem_image_of_mem _ (show t ∈ Icc 0 S from ⟨ht,h⟩)))
  have he : w (t-S) = z t := by rw [hw,add_sub_cancel]
  rw [← he]
  exact le_max_of_le_right ((W.part (t-S)).far G (right_mem_Icc.mpr (sub_nonneg.mpr h))).2

end Sails

end ThreeBody.Release.Escape.Lift
