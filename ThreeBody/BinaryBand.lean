module

public import ThreeBody.RemainingDistance

/-! # Uniform bounds for a drop ending at a prescribed binary collision -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.Binary
open Axis ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r u h d a b c k p l : ℝ} {q v : ℝ → Bodies E} {M : Masses} {Q V : Bodies E}

/-- The target is (r,0,r), where r ranges over a bounded interval away from zero. -/
structure Band where
  M : Masses
  h : ℝ
  l : ℝ
  b : ℝ
  hh : 0 < h
  hl : 0 < l
  hb : 0 < b

namespace Band
variable (D : Band)

def width := diameterCap D.M D.h D.b
def cost := lengthCost D.M D.h
def start := gapBound D.M D.h
def delay := min (D.start^2) ((D.l/2)^2) / D.cost
def buffer (e : ℝ) := earlyGap D.M D.h D.width e
def margin := min (D.l/2) (D.buffer (D.delay/2))

lemma width_pos : 0 < D.width := diameterCap_pos D.M D.h D.hb
lemma cost_pos : 0 < D.cost := lengthCost_pos D.M D.hh
lemma start_pos : 0 < D.start := gapBound_pos D.M D.hh
lemma delay_pos : 0 < D.delay :=
  div_pos (lt_min (sq_pos_of_pos D.start_pos) (sq_pos_of_pos (half_pos D.hl))) D.cost_pos
lemma buffer_pos (e : ℝ) : 0 < D.buffer e := earlyGap_pos D.M D.hh D.width e
lemma margin_pos : 0 < D.margin := lt_min (half_pos D.hl) (D.buffer_pos _)
lemma delay_start : D.delay * D.cost ≤ D.start^2 := by
  rw [delay,div_mul_cancel₀ _ D.cost_pos.ne']
  exact min_le_left _ _
lemma delay_far : D.delay * D.cost ≤ (D.l/2)^2 := by
  rw [delay,div_mul_cancel₀ _ D.cost_pos.ne']
  exact min_le_right _ _

end Band

structure EndPair (D : Band) (T : ℝ) (q v : ℝ → Bodies E) : Prop extends Contact D.M T q v where
  level : D.M.binding (q 0) = D.h
  target : ∃ r ∈ Icc D.l D.b, distances (q T) = (r,0,r)

namespace EndPair
variable {D : Band} (H : EndPair D T q v)
include H

lemma end_norm : ‖distances (q T)‖ ≤ D.b := by
  obtain ⟨r,hr,he⟩ := H.target
  have hh := D.hl.le.trans hr.1
  rw [he]
  simpa [Prod.norm_def,Real.norm_of_nonneg hh,hh] using hr.2

lemma diameter (ht : t ∈ Icc 0 T) : ‖distances (q t)‖ ≤ D.width :=
  H.all_lengths D.hh H.level H.end_norm ht

lemma length_bound (ht : t ∈ Icc 0 T) :
    dist (distances (q t)) (distances (q T)) ^ 2 ≤ (T-t)*D.cost :=
  H.final_lengths D.hh H.level ht

theorem duration : D.delay ≤ T := by
  have hi := (gaps_by_binding (H.rank 0 (left_mem_Ico.mpr H.time)) D.hh H.level.le).2.1
  obtain ⟨r,_,he⟩ := H.target
  have h := (distance_bounds (le_refl (dist (distances (q 0)) (distances (q T))))).2.1
  rw [he,sub_zero,abs_of_pos (D.start_pos.trans_le hi)] at h
  have h₁ := H.length_bound (left_mem_Icc.mpr H.time.le)
  rw [sub_zero,he] at h₁
  exact le_of_mul_le_mul_right (D.delay_start.trans
    ((pow_le_pow_left₀ D.start_pos.le (hi.trans h) 2).trans h₁)) D.cost_pos

theorem safe (hr : 0 < r) (ht : t ∈ Icc 0 (T-r)) :
    SeparatedBy (D.buffer r) (distances (q t)) :=
  H.separated D.hh H.level (H.diameter (left_mem_Icc.mpr H.time.le)) hr ht.1 ht.2

theorem outer (ht : t ∈ Icc 0 T) :
    D.margin ≤ (distances (q t)).1 ∧ D.margin ≤ (distances (q t)).2.2 := by
  rcases le_or_gt t (T-D.delay/2) with h|h
  · have hd := H.safe (half_pos D.delay_pos) ⟨ht.1,h⟩
    exact ⟨(min_le_right _ _).trans hd.1,(min_le_right _ _).trans hd.2.2⟩
  have hs := (H.length_bound ht).trans
    ((mul_le_mul_of_nonneg_right (show T-t ≤ D.delay by linarith only [h,D.delay_pos])
      D.cost_pos.le).trans D.delay_far)
  have ha := distance_bounds (le_of_sq_le_sq hs (half_pos D.hl).le)
  obtain ⟨r,hr,he⟩ := H.target
  rw [he] at ha
  have h₁ : -(D.l/2) ≤ (distances (q t)).1-r := (abs_le.mp ha.1).1
  have h₂ : -(D.l/2) ≤ (distances (q t)).2.2-r := (abs_le.mp ha.2.2).1
  exact ⟨(min_le_left _ _).trans (by linarith only [h₁,hr.1]),
    (min_le_left _ _).trans (by linarith only [h₂,hr.1])⟩

lemma initial_part (ht : t ∈ Icc 0 (D.delay/2)) :
    SeparatedBy D.margin (distances (q t)) :=
  (H.safe (half_pos D.delay_pos) ⟨ht.1,by linarith only [H.duration,ht.2]⟩).mono (min_le_right _ _)

end EndPair

end ThreeBody.Release.Binary
