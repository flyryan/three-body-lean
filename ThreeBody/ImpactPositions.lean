module

public import ThreeBody.ContinuousAllowance

/-! # Enclosing the terminal positions from a noncollinear observation, even if the velocities diverge -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

variable {Z : State E} {z : ℝ → State E} {δ : ℝ}

open Classical in
def impact (M : Masses) (Z : State E) : Bodies E :=
  if H : HitsLine M Z then H.endpoints.choose (untilLine M Z) else Z.1

lemma HitsLine.impact_spec (H : HitsLine M Z) :
    ∃ q v, phase q v 0 = Z ∧ Alignment M (untilLine M Z) q v ∧ impact M Z = q (untilLine M Z) := by
  obtain ⟨v,he,G⟩ := H.endpoints.choose_spec
  exact ⟨_,v,he,G,dite_eq_left H⟩

theorem Alignment.impact_eq (H : Alignment M T q v) : impact M (q 0,v 0) = q T := by
  have h : HitsLine M (q 0,v 0) := ⟨_,q,v,rfl,H⟩
  obtain ⟨p,w,hp,G,he⟩ := h.impact_spec
  obtain ⟨he',ha,_⟩ := G.unique H hp
  rw [he,ha (right_mem_Icc.mpr G.time.le),he']

theorem HitsLine.impact_line (H : HitsLine M Z) : lineup (impact M Z) := by
  obtain ⟨q,v,_,G,he⟩ := H.impact_spec
  rw [he]
  exact G.line

theorem HitsLine.distance (H : HitsLine M Z) (hn : NoSpin M Z.1 Z.2) (hf : M.Represents F)
    (G : Piece M t z) (he : z 0 = Z) (ht : 0 < t) (hs : untilLine M Z ≤ S) :
    leastMass M * dist (impact M Z) (z t).1 ^ 2 ≤
      (untilLine M Z-t)*moveCap M F Z.1 Z.2 S := by
  have hh := H.later ⟨ht,z,he,G⟩
  obtain ⟨q,v,hq,K,hi⟩ := H.impact_spec
  have ha := piece_same G (to_piece K.toStretch hh) (he.trans hq.symm)
    (right_mem_Icc.mpr ht.le) le_rfl
  have h₁ : q 0 = Z.1 := congrArg Prod.fst hq
  have h₂ : v 0 = Z.2 := congrArg Prod.snd hq
  rw [hi,ha,← h₁,← h₂]
  exact K.straight_displacement (by rwa [h₁,h₂]) hf ⟨ht.le,hh⟩ hs

theorem signal_positions [CompleteSpace E] (hn : NoSpin M Z.1 Z.2) (hf : M.Represents F)
    (G : Piece M t z) (he : z 0 = Z) (ht : 0 < t) (hd : 0 < δ)
    (ha : Urgent M δ (z t)) :
    HitsLine M Z ∧ t < untilLine M Z ∧ untilLine M Z < t+δ ∧
      leastMass M * dist (impact M Z) (z t).1 ^ 2 ≤ δ*moveCap M F Z.1 Z.2 (t+δ) := by
  obtain ⟨H,hu,hh⟩ := signal_window hn G he ht hd ha
  have hb := H.distance hn hf G he ht hh.le
  have hp := nonneg_of_mul_nonneg_right
    ((mul_nonneg (least_pos M).le (sq_nonneg _)).trans hb) (sub_pos.mpr hu)
  exact ⟨H,hu,hh,hb.trans (mul_le_mul_of_nonneg_right (by linarith only [hh]) hp)⟩

end ThreeBody.Release
