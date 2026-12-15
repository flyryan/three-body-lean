module

public import ThreeBody.SpatialEscapeStretch

/-! # An exact chord formula in the angle to the pair -/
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

/-- Both squared distances use the same convex combination of the
collinear configurations. This includes an inner collision. -/
lemma mix_angle (x y : E) :
    ∃ s t : ℝ, Mixture s t ∧ (t-s)*(‖x‖*‖y‖)=⟪x,y⟫ := by
  have hh := abs_real_inner_le_norm x y
  set d := ‖x‖*‖y‖
  obtain ⟨hl,hr⟩ := abs_le.mp hh
  rcases lt_or_ge 0 d with h|h
  case inr =>
    refine ⟨1,0,⟨by norm_num,le_rfl,by norm_num⟩,?_⟩
    linarith only [h,hl,hr]
  refine ⟨(d-⟪x,y⟫)/(2*d),(d+⟪x,y⟫)/(2*d),
    ⟨div_nonneg (sub_nonneg.mpr hr) (by positivity),
     div_nonneg (by linarith only [hl]) (by positivity),?_⟩,?_⟩ <;> field_simp <;> ring

lemma Mixture.squares (w : Mixture s t)
    (he : (t-s)*(‖x‖*‖y‖)=⟪x,y⟫) (b : ℝ) :
    ‖x+b • y‖^2 = s*(‖x‖-b*‖y‖)^2 + t*(‖x‖+b*‖y‖)^2 := by
  rw [norm_add_sq_real,real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  linear_combination -(‖x‖^2+b^2*‖y‖^2)*w.sum - 2*b*he

lemma Mixture.average (w : Mixture s t) (ha : a ≤ b) : s*a+t*b ≤ b := by
  calc
    _ ≤ s*b+t*b := add_le_add_left (mul_le_mul_of_nonneg_left ha w.ls) _
    _ = _ := by rw [←add_mul,w.sum,one_mul]

lemma weighted {A B R S : ℝ} (ha : 0 < a) (hb : 0 < b) (w : Mixture s t)
    (h₁ : 1/l ≤ s/A+t/B) (h₂ : 1/m ≤ s/R+t/S)
    (h : a/B+b/S ≤ a/A+b/R) : a/l+b/m ≤ a/A+b/R := by
  have hh := add_le_add (mul_le_mul_of_nonneg_left h₁ ha.le)
    (mul_le_mul_of_nonneg_left h₂ hb.le)
  rw [←mul_div_assoc,←mul_div_assoc,mul_one,mul_one] at hh
  apply hh.trans
  convert! w.swap.average h using 1
  ring

end Tidal.Endpoint

end ThreeBody.Space
