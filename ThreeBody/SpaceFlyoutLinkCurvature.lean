module

public import ThreeBody.SpaceFlyoutLinkExternal

/-! # A sharp change bound from the diagonal of the tidal tensor -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace Shooting
open BoundedPair (Tail Outcome lengthAt clearance Opening angularCost)
open Detection (innerRadius rho positive_gravity)
open Flyout (innerMass outerMass inner_pos outer_pos left_pos right_pos)
open Ejection (separation jacobi radialSpeed)
open RadialPhase (Leg Frequency Clock lenz vector reaction response pairing)
open Scattering (Decay Tracks fixed limited integrate)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k l h : ℝ}
variable {z : ℝ → Phase} {α : ℝ → ℝ} {Zf : ℝ → ℝ → Phase} {Vf : ℝ → Triple3}
namespace Slow

open Newton.Transport (variation curvature)
variable {u v₀ w₀ u' x' y' : E}

def line (x y : E) (t : ℝ) := y + t • (x-y)

lemma line_zero (x y : E) : line x y 0 = y := by simp [line]
lemma line_one (x y : E) : line x y 1 = x := by simp [line]

lemma line_rate (x y : E) (t : ℝ) : HasDerivAt (line x y) (x-y) t := by
  have hr := (hasDerivAt_const t y).add ((hasDerivAt_id' t).smul_const (x-y))
  rw [one_smul,zero_add] at hr
  exact hr

def diag (u w : E) := ‖w‖^2/‖u‖^3 - 3*⟪u,w⟫^2/‖u‖^5

lemma diag_eq (u w : E) : diag u w = ⟪variation u w,w⟫ := by
  rw [diag,variation,inner_sub_left,real_inner_smul_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  simp only [div_eq_mul_inv]
  ring

set_option maxHeartbeats 500000 in
lemma diag_rate {a : ℝ → E} (w : E) (hd : HasDerivAt a u t) (hp : 0 < ‖a t‖) :
    HasDerivAt (fun s => diag (a s) w) ⟪curvature (a t) w,u⟫ t := by
  have hr := radial_rate hp hd
  have hx := hd.inner ℝ (hasDerivAt_const t w)
  simp only [inner_zero_right,zero_add] at hx
  convert! ((hasDerivAt_const t (‖w‖^2)).div (hr.pow 3) (pow_pos hp _).ne').sub
    (((hx.pow 2).const_mul 3).div (hr.pow 5) (pow_pos hp _).ne') using 1
  rw [curvature,inner_sub_left,real_inner_smul_left,real_inner_smul_left,real_inner_comm w u]
  norm_num
  field_simp
  ring

lemma line_diag (hb : 0 < b) (hu : ∀ t ∈ Icc (0:ℝ) 1, b ≤ ‖line x y t‖) (w : E) :
    |⟪variation x w - variation y w,w⟫| ≤ (6*‖x-y‖/b^4) * ‖w‖^2 := by
  have hh := norm_image_sub_le_of_norm_deriv_le_segment_01' (f:=fun t => diag (line x y t) w)
    (f':=fun t => ⟪curvature (line x y t) w,x-y⟫)
    (C:=6*‖x-y‖/b^4 * ‖w‖^2)
    (fun t ht => (diag_rate w (line_rate x y t) (hb.trans_le (hu t ht))).hasDerivWithinAt)
    (fun t ht => by
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_right (Newton.Transport.curvature_bound hb
          (hu t (Ico_subset_Icc_self ht)) w) (norm_nonneg (x-y))).trans_eq (by ring)))
  rwa [Real.norm_eq_abs,line_one,line_zero,diag_eq,diag_eq,←inner_sub_left] at hh

end Slow

end Shooting
end Tidal

end ThreeBody.Space
