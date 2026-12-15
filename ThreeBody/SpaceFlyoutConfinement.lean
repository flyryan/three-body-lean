module

public import ThreeBody.SpaceFlyoutExterior
public import ThreeBody.SpaceFlyoutBend

/-! # Energy prevents the chosen pair from crossing its trial radius -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace BoundedPair
open Detection (outerRadius innerRadius rho positive_gravity)
open Flyout (innerMass outerMass inner_pos outer_pos)
open Ejection (separation jacobi radialSpeed radialAccel weight force Pass Law reserve Journey)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k : ℝ}
/-- The energy budget of the pair at an ordinary instant. -/
lemma binding_le (M : Masses) (hd : 0 < d) (hs : d ≤ separation P) :
    M.binding P ≤ binding M / innerRadius P + outerMass M * Detection.gravity M / d := by
  obtain ⟨hb,hc⟩ := le_min_iff.mp hs
  have hm := mul_pos M.grav M.h₁
  have h₁ := div_le_div_of_nonneg_left (mul_pos hm M.h₂).le hd hb
  have h₂ := div_le_div_of_nonneg_left (mul_pos hm M.h₃).le hd hc
  have hi := add_le_add h₁ h₂
  rw [Flyout.weighted_identity M d d,←add_div,Flyout.split M] at hi
  unfold Masses.binding binding innerRadius pair Detection.gravity
  simp only [div_eq_mul_inv] at hi ⊢
  linarith only [hi]

lemma budget (h : Physical M e f t) (hr : 0 < innerRadius (f t))
    (hc : 0 < clearance M L f t) (hi : innerRadius (f t) ≤ L) :
    outerMass M * Ejection.reserve (Detection.gravity M) (clearance M L f)
      (radialSpeed M f) t / 2 ≤ e + binding M / innerRadius (f t) := by
  have hd : clearance M L f t ≤ separation (f t) := below M hi
  have ho := Ejection.outside_regular (hc.trans_le hd) hr
  have he := (h.regular ho).1
  rw [Masses.energyOf,Flyout.kinetic_identity] at he
  have hx : 0 < ‖Flyout.offset M (f t)‖ := (hr.trans_le hi).trans (sub_pos.mp hc)
  have hv : radialSpeed M f t ^ 2 ≤ ‖Flyout.offset M (deriv f t)‖^2 := by
    have hz : deriv (jacobi M f) t = Flyout.offset M (deriv f t) :=
      (Flyout.offset_deriv M (h.regular ho).2.1.hasDerivAt).deriv
    rw [Ejection.radialSpeed,hz]
    simpa only [sq_abs,Ejection.jacobi] using pow_le_pow_left₀ (abs_nonneg _)
      (Early.projection _ (Flyout.offset M (deriv f t)) hx) 2
  have hw := mul_le_mul_of_nonneg_left hv (outer_pos M).le
  have hb := binding_le M hc hd
  have ha := mul_nonneg (inner_pos M).le (sq_nonneg ‖pair (deriv f t)‖)
  unfold Ejection.reserve
  simp only [div_eq_mul_inv] at hb ⊢
  linarith only [he,hw,hb,ha]

/-- A single observation, using no lower bound on the inner radius. -/
structure Opening (M : Masses) (e L : ℝ) (f : ℝ → Triple3) (T : ℝ) : Prop where
  short : innerRadius (f T) < L
  start : Ejection.Pass (Detection.gravity M) (clearance M L f) (radialSpeed M f) T
  bound : e + binding M/L <
    outerMass M * Ejection.reserve (Detection.gravity M) (clearance M L f)
      (radialSpeed M f) T / 2

lemma Opening.pos (i : Opening M e L f T) : 0 < L :=
  lt_of_le_of_lt (norm_nonneg _) i.short

lemma Opening.tighter (i : Opening M e L f T) (h : Physical M e f t)
    (hc : 0 < clearance M L f t)
    (hg : Ejection.reserve (Detection.gravity M) (clearance M L f) (radialSpeed M f) T ≤
      Ejection.reserve (Detection.gravity M) (clearance M L f) (radialSpeed M f) t)
    (hi : innerRadius (f t) ≤ L) : innerRadius (f t) < L := by
  apply lt_of_le_of_ne hi
  intro heq
  have hr := budget h (heq.symm ▸ i.pos) hc hi
  rw [heq] at hr
  exact i.bound.not_ge ((div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hg (outer_pos M).le) two_pos.le).trans hr)

end BoundedPair
end Tidal

end ThreeBody.Space
