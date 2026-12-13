module

public import ThreeBody.BrakePrefix

/-! # A continuous position at the end of the maximal fall -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

namespace OpenDrop
variable (H : OpenDrop M T q v)
include H

theorem position_limit [CompleteSpace E] :
    ∃ X, Tendsto q (𝓝[<] T) (𝓝 X) := by
  have hh := Sundman.binding_pos M (Sundman.ordinary_triangle M (H.rank 0
    (left_mem_Ico.mpr H.time)))
  have hm := least_pos M
  have hp : 0 < 2*(M.binding (q 0)*T)/leastMass M :=
    div_pos (mul_pos (by norm_num) (mul_pos hh H.time)) hm
  apply register_end H.time hp
  intro a b ha hb hab
  obtain ⟨u,hu,hw⟩ := exists_between hb
  have hd := (H.truncate ⟨ha.trans_lt (hab.trans hu),hw⟩).contact.displacement ha hab hu
  rw [← mul_div_assoc,le_div_iff₀ hm]
  have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb.le hh.le)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sub_nonneg.mpr hab.le))
  linarith only [hd,h]

theorem close [CompleteSpace E] : ∃ p, p 0 = q 0 ∧ Contact M T p v := by
  obtain ⟨X,hX⟩ := H.position_limit
  let p := fun s => if s < T then q s else X
  have hp (s : ℝ) (hs : s < T) : p s = q s := ite_eq_left hs
  have hd (s : ℝ) (hs : s ∈ Ico 0 T) : HasDerivAt p (v s) s :=
    (H.speed s hs).congr_of_eventuallyEq (eventually_of_mem (gt_mem_nhds hs.2) hp)
  have he : ContinuousWithinAt p (Iio T) T := by
    have hw : p T = X := ite_eq_right (lt_irrefl T)
    unfold ContinuousWithinAt
    rw [hw]
    exact hX.congr' (eventually_of_mem self_mem_nhdsWithin fun s hs => (hp s hs).symm)
  refine ⟨p,hp 0 H.time,H.time,H.rest,?_,fun s hs => by rw [hp s hs.2];exact H.rank s hs,
    hd,fun s hs => by rw [hp s hs.2];exact H.newton s hs⟩
  intro s hs
  rcases hs.2.eq_or_lt with h|h
  · subst s
    exact he.insert.mono (fun u hu => hu.2.eq_or_lt)
  exact (hd s ⟨hs.1,h⟩).continuousAt.continuousWithinAt

end OpenDrop

theorem maximal [CompleteSpace E] (M : Masses) (h : triangle Q) :
    ∃ q v, q 0 = Q ∧ Contact M (horizon M Q) q v := by
  obtain ⟨T,_,H⟩ := from_rest M h (P := fun _ => True) (Eventually.of_forall fun _ => trivial)
  obtain ⟨q,v,h₀,K,_⟩ := H.self_of_nhds
  subst Q
  obtain ⟨p,w,hp,G⟩ := K.full
  obtain ⟨z,hz,F⟩ := G.close
  exact ⟨z,w,hz.trans hp,F⟩

end ThreeBody.Release
