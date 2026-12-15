module

public import ThreeBody.SpaceFlyoutCycle

/-! # Removing the identity of the close pair from the bound -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace Ejection
open Detection (outerRadius innerRadius gravity rho slope height)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k : ℝ}

/-- Longest side, including degenerate configurations. -/
def diameter (P : Triple3) := max ‖P.2.1-P.1‖ (max ‖P.2.2-P.2.1‖ ‖P.2.2-P.1‖)

lemma diameter_next (P : Triple3) : diameter (Cycle.labels P) = diameter P := by
  simp only [diameter,Cycle.labels]
  rw [norm_sub_rev P.1 P.2.2,norm_sub_rev P.1 P.2.1]
  rw [←max_assoc,max_comm (max _ _) _]

lemma separation_le (P : Triple3) : separation P ≤ diameter P :=
  (min_le_left _ _).trans (le_max_left _ _)

lemma radius_le (M : Masses) (P : Triple3) : outerRadius M P ≤ diameter P := by
  have he : Flyout.offset M P =
      Flyout.left M • (P.1 - P.2.1) + Flyout.right M • (P.1 - P.2.2) := by
    rw [Flyout.offset_eq,
      show Flyout.left M = 1-Flyout.right M by linarith only [Flyout.split M]]
    module
  rw [outerRadius,he]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (Flyout.left_pos M).le,
    Real.norm_of_nonneg (Flyout.right_pos M).le,norm_sub_rev P.1 P.2.1,norm_sub_rev P.1 P.2.2]
  have hb : ‖P.2.1-P.1‖ ≤ diameter P := le_max_left _ _
  have hc : ‖P.2.2-P.1‖ ≤ diameter P := (le_max_right _ _).trans (le_max_right _ _)
  have hg := add_le_add (mul_le_mul_of_nonneg_left hb (Flyout.left_pos M).le)
    (mul_le_mul_of_nonneg_left hc (Flyout.right_pos M).le)
  rwa [←add_mul,Flyout.split,one_mul] at hg

lemma height_mono : Monotone Detection.height := by
  intro x y he
  rcases le_total x 0 with h|h
  · rw [Detection.height_zero h]
    exact Detection.height_nonneg _
  exact mul_le_mul he (Real.sqrt_le_sqrt he) (Real.sqrt_nonneg _) (h.trans he)

lemma height_le (M : Masses) (L : ℝ) (P : Triple3) :
    Detection.height (gap M L P) ≤ Detection.height (diameter P-2*L) :=
  height_mono ((min_le_left _ _).trans (sub_le_sub (radius_le M P) (le_refl (2*L))))

/-- Identify the outsider only at the later observation. Even if
the closest pair changed in the interim, the bound at the earlier
observation holds with that same label. -/
lemma edge_height (M : Masses) (hr : innerRadius P ≤ L) :
    Detection.height (diameter P-3*L) ≤ Detection.height (gap M L P) := by
  rw [gap_eq M hr]
  have hi : diameter P ≤ outerRadius M P + L := by
    have hk : 0 ≤ outerRadius M P := norm_nonneg _
    apply max_le
    · linarith only [hr,(abs_le.mp (near_left M P)).2]
    apply max_le
    · exact hr.trans (le_add_of_nonneg_left hk)
    linarith only [hr,(abs_le.mp (near_right M P)).2]
  apply height_mono
  linarith only [hi]

lemma Short.channel (h : Short M e L) (H : Physical M e f t) :
    innerRadius (f t) ≤ L ∨ innerRadius (Cycle.next f t) ≤ L ∨
      innerRadius (Cycle.next (Cycle.next f) t) ≤ L := by
  by_cases ha : L < separation (f t)
  · exact .inl (h.small H ha)
  right
  rw [separation] at ha
  simp only [Cycle.next,Cycle.labels,innerRadius,pair]
  rw [norm_sub_rev (f t).1 (f t).2.2]
  exact (min_le_iff.mp (le_of_not_gt ha)).symm

end Ejection
end Tidal

end ThreeBody.Space
