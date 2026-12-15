module

public import ThreeBody.SpatialEscapeAngle

/-! # Potential and force estimates for every spatial configuration -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Tidal.Endpoint
open Burrau
variable {P Z : Triple3} {B C U W : E} {j L v R α β l m h γ : ℝ} {n i : ℕ}

/-- With a ≤ b the worst of all orientations puts mass fraction a
closer to the outsider. It gives the same answer for both powers. -/
lemma aligned_bound (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b)
    (hi : ‖y‖ ≤ L) (hn : b*L < ‖x‖) :
    a/‖x+b • y‖ + b/‖x-a • y‖ ≤ work a b ‖x‖ L ∧
    a/‖x+b • y‖^2 + b/‖x-a • y‖^2 ≤ field a b ‖x‖ L := by
  have hr := norm_nonneg y
  have h := (mul_le_mul_of_nonneg_left hi hb.le).trans_lt hn
  have h' := (mul_le_mul_of_nonneg_right hab hr).trans_lt h
  obtain ⟨s,t,w,he⟩ := mix_angle x y
  obtain ⟨h₁,h₂,_⟩ := point_pos ha hb hr h
  obtain ⟨h₃,h₄,_⟩ := point_pos hb ha hr h'
  have hh : ‖x-a • y‖^2 = s*(‖x‖+a*‖y‖)^2 + t*(‖x‖-a*‖y‖)^2 := by
    simpa only [neg_mul,neg_smul,neg_neg,sub_neg_eq_add,sub_eq_add_neg] using w.squares he (-a)
  obtain ⟨ha₁,ha₂⟩ := w.bound h₁ h₄ (norm_nonneg _) (w.squares he b)
  obtain ⟨hb₁,hb₂⟩ := w.bound h₂ h₃ (norm_nonneg _) hh
  obtain ⟨hw,hf⟩ := flip_le ha hb hr hab h
  obtain ⟨hw',hf'⟩ := reaches ha hb hr hi hn
  rw [work,work,add_comm (b/_)] at hw
  rw [field,field,add_comm (b/_)] at hf
  exact ⟨(weighted ha hb w ha₁ hb₁ hw).trans hw',
    (weighted ha hb w ha₂ hb₂ hf).trans hf'⟩

lemma both (ha : 0 < a) (hb : 0 < b)
    (hi : ‖y‖ ≤ L) (hn : max a b*L < ‖x‖) :
    a/‖x+b • y‖ + b/‖x-a • y‖ ≤ work (min a b) (max a b) ‖x‖ L ∧
    a/‖x+b • y‖^2 + b/‖x-a • y‖^2 ≤ field (min a b) (max a b) ‖x‖ L := by
  rcases le_total a b with h|h
  · rw [min_eq_left h,max_eq_right h]
    rw [max_eq_right h] at hn
    exact aligned_bound ha hb h hi hn
  rw [min_eq_right h,max_eq_left h,add_comm (a/_),add_comm (a/_^2)]
  rw [max_eq_left h] at hn
  simpa only [smul_neg,sub_neg_eq_add,←sub_eq_add_neg] using
    aligned_bound hb ha h (show ‖-y‖ ≤ L by rwa [norm_neg]) hn

end Tidal.Endpoint

end ThreeBody.Space
