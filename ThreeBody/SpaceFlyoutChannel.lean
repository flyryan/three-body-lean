module

public import ThreeBody.SpaceFlyoutShort

/-! # A continuous separation function specific to one escaping body -/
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

/-- This continuous gap only becomes positive when A is far from both
B and C. At positive values it is locally just the Jacobi radius minus
a constant, even at a B–C contact. -/
def gap (M : Masses) (L : ℝ) (P : Triple3) :=
  min (outerRadius M P-2*L) (separation P-L)

lemma gap_continuous (M : Masses) (L : ℝ) : Continuous (gap M L) :=
  ((Flyout.offset_cont M).norm.sub continuous_const).min
    (separation_continuous.sub continuous_const)

lemma near_left (M : Masses) (P : Triple3) :
    |‖P.2.1-P.1‖-outerRadius M P| ≤ innerRadius P := by
  rw [norm_sub_rev,Flyout.first M P]
  apply (abs_norm_sub_norm_le ((Flyout.offset M P)+Flyout.right M • pair P)
    (Flyout.offset M P)).trans
  rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (Flyout.right_pos M).le]
  exact mul_le_of_le_one_left (norm_nonneg _) (Detection.right_unit M)

lemma near_right (M : Masses) (P : Triple3) :
    |‖P.2.2-P.1‖-outerRadius M P| ≤ innerRadius P := by
  rw [norm_sub_rev,Flyout.second M P]
  apply (abs_norm_sub_norm_le ((Flyout.offset M P)+(-Flyout.left M) • pair P)
    (Flyout.offset M P)).trans
  rw [add_sub_cancel_left,norm_smul,norm_neg,Real.norm_of_nonneg (Flyout.left_pos M).le]
  exact mul_le_of_le_one_left (norm_nonneg _) (Detection.left_unit M)

lemma near_pair (M : Masses) (P : Triple3) :
    |separation P-outerRadius M P| ≤ innerRadius P := by
  unfold separation
  rcases min_choice ‖P.2.1-P.1‖ ‖P.2.2-P.1‖ with h|h
  · rw [h]; exact near_left _ _
  rw [h]
  exact near_right _ _

lemma gap_sep (M : Masses) (L : ℝ) (P : Triple3) :
    gap M L P + L ≤ separation P :=
  (le_sub_iff_add_le).mp (min_le_right _ _)

lemma gap_room (M : Masses) (L : ℝ) (P : Triple3) :
    gap M L P + 2*L ≤ outerRadius M P :=
  (le_sub_iff_add_le).mp (min_le_left _ _)

lemma gap_eq (M : Masses) (hi : innerRadius P ≤ L) :
    gap M L P = outerRadius M P-2*L := by
  apply min_eq_left
  linarith only [hi,(abs_le.mp (near_pair M P)).1]

lemma Short.span (h : Short M e L) (H : Physical M e f t) :
    separation (f t) ≤ 3*L + max 0 (gap M L (f t)) := by
  rcases le_or_gt (separation (f t)) L with hl|hl
  · linarith only [hl,h.pos,le_max_left 0 (gap M L (f t))]
  have hk := h.small H hl
  rw [gap_eq M hk]
  linarith only [hk,(abs_le.mp (near_pair M (f t))).2,
    le_max_right 0 (outerRadius M (f t)-2*L)]

lemma Short.local_gap (h : Short M e L) (A : Flight M e D f) (ht : t ∈ D)
    (hp : 0 < gap M L (f t)) :
    (fun u => gap M L (f u)) =ᶠ[𝓝 t] (fun u => rho M f u - 2*L) := by
  have hd : L < separation (f t) := by linarith only [hp,gap_sep M L (f t)]
  have hc := separation_continuous.continuousAt.comp (A.laws t ht).cont
  filter_upwards [A.near ht,hc (lt_mem_nhds hd)] with u hu hsep
  exact gap_eq M (h.small hu hsep)

end Ejection
end Tidal

end ThreeBody.Space
