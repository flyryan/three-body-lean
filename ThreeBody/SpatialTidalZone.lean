module

public import ThreeBody.SpatialTidalEnergy

/-! # Separating the third body from the segment between the two others -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Tidal
open Burrau Flyout
variable {P Z : Triple3} {B C U W : E} {j v l : ℝ}

namespace Bounds
variable {b : Bounds M}

structure Zone (b : Bounds M) (P : Triple3) : Prop where
  outer : 0 < b.gap P
  small : ‖pair P‖ ≤ b.L
  big : b.minimum ≤ ‖pair P‖

lemma Check.zone (h : b.Check P Z) : b.Zone P :=
  ⟨h.clear,h.inside.2.le,h.inside.1.le⟩

namespace Zone

lemma radius (h : b.Zone P) : 0 < ‖Flyout.offset M P‖ := by
  have ho := h.outer
  unfold gap at ho
  linarith only [ho,mul_pos b.weight b.length]

lemma segment (h : b.Zone P) (hs : s ∈ Icc (0:ℝ) 1) :
    b.gap P ≤ ‖P.2.1-P.1+s • pair P‖ := by
  have hb : |s-right M| ≤ b.w := by
    rw [abs_le]
    constructor <;> linarith only [hs.1,hs.2,Flyout.split M,b.coversB,b.coversC]
  have hu := norm_sub_le ((s-right M) • pair P) (P.2.1-P.1+s • pair P)
  have hx : (s-right M) • pair P - (P.2.1-P.1+s • pair P) = Flyout.offset M P := by
    unfold Flyout.offset
    module
  rw [hx,norm_smul,Real.norm_eq_abs] at hu
  unfold gap
  linarith only [hu,mul_le_mul hb h.small (norm_nonneg _) b.weight.le]

lemma clear (h : b.Zone P) :
    b.gap P ≤ ‖P.2.1-P.1‖ ∧ b.gap P ≤ ‖P.2.2-P.1‖ := by
  have ha := h.segment (left_mem_Icc.mpr zero_le_one)
  have hb := h.segment (right_mem_Icc.mpr zero_le_one)
  rw [zero_smul,add_zero] at ha
  rw [one_smul,show P.2.1-P.1 + pair P = P.2.2-P.1 by unfold pair; abel] at hb
  exact ⟨ha,hb⟩

lemma apart (h : b.Zone P) : Newton.Apart P (min (b.gap P) b.minimum) :=
  ⟨(min_le_left ..).trans h.clear.1,(min_le_right ..).trans h.big,
    (min_le_left ..).trans h.clear.2⟩

lemma ordinary (h : b.Zone P) : Sundman.ordinary P :=
  h.apart.ordinary (lt_min h.outer b.lower)

lemma force (h : b.Zone P) :
    ‖Flyout.offset M (M.accel P)‖ ≤ M.G*M.total / b.gap P^2 := by
  have hm := mul_pos M.grav M.total_pos
  rw [Flyout.offset_accel,norm_smul,Real.norm_of_nonneg hm.le,div_eq_mul_one_div (M.G*M.total)]
  apply mul_le_mul_of_nonneg_left _ hm.le
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (left_pos M).le,
    Real.norm_of_nonneg (right_pos M).le]
  have hx := add_le_add
    (mul_le_mul_of_nonneg_left (Newton.Tight.pull_size h.outer h.clear.1) (left_pos M).le)
    (mul_le_mul_of_nonneg_left (Newton.Tight.pull_size h.outer h.clear.2) (right_pos M).le)
  simpa only [←add_mul,Flyout.split M,one_mul,one_div] using hx

end Zone

end Bounds

end Tidal

end ThreeBody.Space
