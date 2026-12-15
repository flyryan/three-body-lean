module

public import ThreeBody.SpatialEscapeChord

/-! # Choosing the larger of the two collinear endpoint values -/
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

/-- The smaller fraction a sits on the near side when a ≤ b. -/
def work (a b R r : ℝ) := a/(R-b*r)+b/(R+a*r)
def field (a b R r : ℝ) := a/(R-b*r)^2+b/(R+a*r)^2

lemma point_pos (ha : 0 < a) (hb : 0 < b) (hr : 0 ≤ r)
    (hn : b*r < R) : 0 < R-b*r ∧ 0 < R+a*r ∧ R-b*r ≤ R+a*r := by
  have h₁ := mul_nonneg ha.le hr
  have h₂ := mul_nonneg hb.le hr
  exact ⟨sub_pos.mpr hn,add_pos_of_pos_of_nonneg (h₂.trans_lt hn) h₁,
    (sub_le_self _ h₂).trans (le_add_of_nonneg_right h₁)⟩

lemma flip_le (ha : 0 < a) (hb : 0 < b) (hr : 0 ≤ r)
    (hab : a ≤ b) (hn : b*r < R) :
    work b a R r ≤ work a b R r ∧ field b a R r ≤ field a b R r := by
  have hm := mul_le_mul_of_nonneg_right hab hr
  obtain ⟨h₁,h₂,_⟩ := point_pos ha hb hr hn
  obtain ⟨h₃,h₄,_⟩ := point_pos hb ha hr (hm.trans_lt hn)
  have hp := mul_pos h₁ h₄
  have hp' := mul_pos h₃ h₂
  have hg : 0 < R := (mul_nonneg hb.le hr).trans_lt hn
  have hi : (R-b*r)*(R+b*r) ≤ (R-a*r)*(R+a*r) := by
    rw [mul_comm (R-b*r),mul_comm (R-a*r),←sq_sub_sq,←sq_sub_sq]
    exact sub_le_sub_left (pow_le_pow_left₀ (mul_nonneg ha.le hr) hm 2) _
  constructor
  · have hh := div_le_div_of_nonneg_left (show 0 ≤ 2*a*b*r by positivity) hp hi
    rw [work,work]
    rw [show 2*a*b*r/((R-a*r)*(R+a*r)) = b/(R-a*r)-b/(R+a*r) by field_simp;ring,
      show 2*a*b*r/((R-b*r)*(R+b*r)) = a/(R-b*r)-a/(R+b*r) by field_simp;ring] at hh
    linarith only [hh]
  have hh := div_le_div_of_nonneg_left (show 0 ≤ 4*R*a*b*r by positivity)
    (pow_pos hp 2) (pow_le_pow_left₀ hp.le hi 2)
  rw [show 4*R*a*b*r/((R-a*r)*(R+a*r))^2 = b/(R-a*r)^2-b/(R+a*r)^2 by field_simp;ring,
    show 4*R*a*b*r/((R-b*r)*(R+b*r))^2 = a/(R-b*r)^2-a/(R+b*r)^2 by field_simp;ring] at hh
  unfold field
  linarith only [hh]

end Tidal.Endpoint

end ThreeBody.Space
