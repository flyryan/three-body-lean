module

public import ThreeBody.SpaceEarlyEnvelope

/-! # Reduce the actual three-dimensional outer potential and force to one projection. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
namespace Burrau
open Seven (masses initial)
namespace Early

variable {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S t s z u v a b c d r e k : ℝ}

def outward (x y : E) := ⟪x,y⟫ / ‖x‖
def radial (P Z : Triple3) := outward (away P) (away Z)
def reserve (P Z : Triple3) := (radial P Z)^2 - 24 * potential ‖away P‖

lemma projection (x y : E) (hp : 0 < ‖x‖) : |outward x y| ≤ ‖y‖ := by
  rw [outward,abs_div,abs_of_pos hp,div_le_iff₀ hp,mul_comm]
  exact abs_real_inner_le_norm x y

lemma sum_projection (x y : E) (hp : 0 < ‖x‖) (a : ℝ) :
    ‖x‖+a*outward x y ≤ ‖x+a • y‖ := by
  have hh := (le_abs_self _).trans (projection x (x+a • y) hp)
  rw [outward,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq] at hh
  rwa [outward,show ‖x‖+a*(⟪x,y⟫ / ‖x‖) =
    (‖x‖^2+a*⟪x,y⟫)/‖x‖ by field_simp]

lemma nearA (P : Triple3) : P.1-P.2.1 = away P + (5/9:ℝ) • pair P := by
  unfold away pair
  module
lemma nearB (P : Triple3) : P.1-P.2.2 = away P + (-4/9:ℝ) • pair P := by
  unfold away pair
  module

structure Room (P : Triple3) : Prop where
  small : ‖pair P‖ ≤ 6/5
  dist : 47/10 ≤ ‖away P‖

variable (h : Room P)
include h

lemma Room.pos : 0 < ‖away P‖ := lt_of_lt_of_le (by norm_num) h.dist

lemma Room.project : |outward (away P) (pair P)| ≤ 6/5 :=
  (projection _ _ h.pos).trans h.small

lemma Room.near :
    ‖away P‖+5/9*outward (away P) (pair P) ≤ ‖P.2.1-P.1‖ ∧
    ‖away P‖-4/9*outward (away P) (pair P) ≤ ‖P.2.2-P.1‖ := by
  rw [norm_sub_rev P.2.1,norm_sub_rev P.2.2,nearA P,nearB P,sub_eq_add_neg,←neg_mul,←neg_div]
  exact ⟨sum_projection _ _ h.pos _,sum_projection _ _ h.pos _⟩

lemma Room.clear :
    ‖away P‖-2/3 ≤ ‖P.2.1-P.1‖ ∧ ‖away P‖-2/3 ≤ ‖P.2.2-P.1‖ := by
  obtain ⟨ha,hb⟩ := h.near
  obtain ⟨hz,hw⟩ := abs_le.mp h.project
  constructor <;> linarith only [ha,hb,hz,hw]

lemma Room.binding :
    12/‖P.2.1-P.1‖ + 15/‖P.2.2-P.1‖ ≤ 27 * potential ‖away P‖ := by
  obtain ⟨ha,hb⟩ := h.near
  obtain ⟨h₁,h₂⟩ := weights h.dist h.project
  have h₃ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤12) h₁ ha
  have h₄ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤15) h₂ hb
  have h₅ := (extremes h.dist h.project).1
  unfold mean at h₅
  simp only [div_eq_mul_inv] at h₃ h₄ h₅ ⊢
  linarith only [h₃,h₄,h₅]

lemma Room.accel : ‖away (masses.accel P)‖ ≤ 12 * force ‖away P‖ := by
  rw [outer_law]
  obtain ⟨ha,hb⟩ := h.near
  obtain ⟨h₁,h₂⟩ := weights h.dist h.project
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 16/3),
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 20/3)]
  have h₃ := Newton.Tight.pull_size h₁ ha
  have h₄ := Newton.Tight.pull_size h₂ hb
  have h₅ := (extremes h.dist h.project).2
  unfold meanSq at h₅
  simp only [div_eq_mul_inv] at h₃ h₄ h₅ ⊢
  linarith only [h₃,h₄,h₅]

end Early

end Burrau

end ThreeBody.Space
