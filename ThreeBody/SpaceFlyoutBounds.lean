module

public import ThreeBody.SpaceFlyoutMean

/-! # Observation from the inner barycenter at any ratio of the three masses. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open Burrau
namespace Flyout

variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S t s z u v a b c d r e k L j : ℝ}

/-- From the center of mass of B and C to A. -/
def offset (M : Masses) (P : Triple3) := (P.1-P.2.1) - right M • pair P
def speed (M : Masses) (P Z : Triple3) := Early.outward (offset M P) (offset M Z)
def factor (M : Masses) := M.G * M.total * (13/12)
def credit (M : Masses) (P Z : Triple3) :=
  speed M P Z ^ 2 - 2 * factor M / ‖offset M P‖

lemma factor_pos (M : Masses) : 0 < factor M :=
  mul_pos (mul_pos M.grav M.total_pos) (by norm_num)

lemma offset_eq (M : Masses) (P : Triple3) :
    offset M P = P.1 - (left M • P.2.1 + right M • P.2.2) := by
  rw [show left M = 1-right M by linarith only [split M]]
  unfold offset pair
  module

lemma first (M : Masses) (P : Triple3) :
    P.1-P.2.1 = offset M P + right M • pair P := by
  simp [offset]

lemma second (M : Masses) (P : Triple3) :
    P.1-P.2.2 = offset M P + (-left M) • pair P := by
  rw [show left M = 1-right M by linarith only [split M]]
  unfold offset pair
  module

structure Room (M : Masses) (L : ℝ) (P : Triple3) : Prop where
  large : 4*L ≤ ‖offset M P‖
  small : ‖pair P‖ ≤ L
  pos : 0 < L

variable (h : Room M L P)
include h

lemma Room.posR : 0 < ‖offset M P‖ := by linarith only [h.pos,h.large]

lemma Room.project : |Early.outward (offset M P) (pair P)| ≤ ‖offset M P‖ / 4 :=
  (Early.projection _ _ h.posR).trans (by linarith only [h.small,h.large])

lemma Room.segment (hs : s ∈ Icc (0:ℝ) 1) :
    ‖offset M P‖-L ≤ ‖P.2.1-P.1+s • pair P‖ := by
  have hb : |s-right M| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith only [hs.1,hs.2,split M,right_pos M,left_pos M]
  have hu := norm_sub_le ((s-right M) • pair P) (P.2.1-P.1+s • pair P)
  have hx : (s-right M) • pair P - (P.2.1-P.1+s • pair P) = offset M P := by
    unfold offset
    module
  rw [hx,norm_smul,Real.norm_eq_abs] at hu
  linarith only [hu,mul_le_mul hb h.small (norm_nonneg _) (by norm_num)]

lemma Room.clear :
    3*L ≤ ‖P.2.1-P.1‖ ∧ 3*L ≤ ‖P.2.2-P.1‖ := by
  have ha := h.segment (left_mem_Icc.mpr zero_le_one)
  have hb := h.segment (right_mem_Icc.mpr zero_le_one)
  rw [zero_smul,add_zero] at ha
  rw [one_smul,show P.2.1-P.1 + pair P = P.2.2-P.1 by unfold pair; abel] at hb
  constructor <;> linarith only [ha,hb,h.large]

lemma Room.square :
    left M/‖P.2.1-P.1‖^2 + right M/‖P.2.2-P.1‖^2 ≤ 13/12/‖offset M P‖^2 := by
  refine mean_sq (left_pos M) (right_pos M) (split M) h.posR h.project ?_ ?_
  · rw [norm_sub_rev,first M]
    exact Early.sum_projection _ _ h.posR _
  · rw [norm_sub_rev,second M,sub_eq_add_neg,← neg_mul]
    exact Early.sum_projection _ _ h.posR _

lemma Room.average :
    left M/‖P.2.1-P.1‖ + right M/‖P.2.2-P.1‖ ≤ 13/12/‖offset M P‖ :=
  mean_linear (left_pos M) (right_pos M) (split M) h.posR
    (by linarith only [h.pos,h.clear.1]) (by linarith only [h.pos,h.clear.2]) h.square

end Flyout

end ThreeBody.Space
