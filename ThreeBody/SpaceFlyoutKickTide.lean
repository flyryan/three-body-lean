module

public import ThreeBody.SpaceFlyoutKickShape

/-! # Exact angular acceleration as an orientation factor times a scalar coefficient -/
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
namespace Tilt

variable {p q : ℝ} {speed : ℝ → ℝ}

open RadialPhase (instant outside)
variable {R u F W j' : ℝ}
namespace Kick

lemma factor_identity (ha : 0 < a) (hb : 0 < b) (hr : 0 < R)
    (hq : a^2-b^2 = 2*q) (w : ℝ) :
    w*((b^3)⁻¹-(a^3)⁻¹)*R^3 =
      (q/R)*(w/R)*factorQ (a/R) (b/R) := by
  suffices he : q = (a^2-b^2)/2 by
    rw [he,factorQ]
    field_simp
    ring
  linarith only [hq]

def orientation (x y : E) := ⟪x,y⟫*moment x y 2

theorem scaled (hi : 0 < separation P) (hr : 0 < size P) :
    drive P * size P^3 =
      orientation (pair P) (face (Flyout.offset mass P)) * factorQ (plus P) (minus P) := by
  have hl : 0 < ‖P.2.1-P.1‖ := (lt_min_iff.mp hi).1
  have hu : 0 < ‖P.2.2-P.1‖ := (lt_min_iff.mp hi).2
  have he : ‖P.2.1-P.1‖^2 - ‖P.2.2-P.1‖^2 = 2 * quad P := by
    rw [plus_sq,minus_sq];ring
  rw [drive,torque_identity,factor_identity hl hu hr he,plus,minus]
  congr 1
  rw [orientation,face,real_inner_smul_right,quad,size]
  simp [moment]
  ring

lemma projection_error (hr : 0 ≤ r) (hx : ‖x-r • base‖ ≤ 14/1000000)
    (hu : r ≤ 11/10) (hy : ‖y-axis‖ ≤ 1/10000000) (hn : ‖y‖ = 1) :
    |⟪x,y⟫ - 3/5*r| ≤ 15/1000000 ∧ |moment x y 2 - 4/5*r| ≤ 15/1000000 := by
  have hb := abs_real_inner_le_norm (x-r • base) y
  have hc := abs_real_inner_le_norm base (y-axis)
  have hm := (Slow.component _).trans (moment_le (x-r • base) y)
  have hs := (Slow.component _).trans (moment_le base (y-axis))
  rw [hn,mul_one,inner_sub_left,real_inner_smul_left] at hb
  rw [base_norm,one_mul,inner_sub_right,
    show ⟪base,axis⟫ = 3/5 by norm_num [base,axis,dot3]] at hc
  rw [hn,mul_one,show moment (x-r • base) y 2 = moment x y 2 - r*moment base y 2 by
    simp [moment];ring] at hm
  rw [base_norm,one_mul,show moment base (y-axis) 2 = moment base y 2 - 4/5 by
    norm_num [moment,base,axis]] at hs
  have h (v w q : ℝ) (hv : |v-r*w| ≤ ‖x-r • base‖) (hw : |w-q| ≤ ‖y-axis‖) :
      |v-q*r| ≤ 15/1000000 := by
    rw [show v-q*r = (v-r*w)+r*(w-q) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg hr]
    exact (add_le_add (hv.trans hx)
      (mul_le_mul hu (hw.trans hy) (abs_nonneg _) (by norm_num))).trans (by norm_num)
  exact ⟨h _ _ _ hb hc,h _ _ _ hm hs⟩

lemma product_error (hr : 0 ≤ r) (hx : ‖x-r • base‖ ≤ 14/1000000)
    (hu : r ≤ 11/10) (hy : ‖y-axis‖ ≤ 1/10000000) (hn : ‖y‖ = 1) (hx' : ‖x‖ = r) :
    |orientation x y - 12/25*r^2| ≤ 3/100000 := by
  obtain ⟨h₁,h₂⟩ := projection_error hr hx hu hy hn
  have hm := (Slow.component _).trans (moment_le x y)
  rw [hx',hn,mul_one] at hm
  rw [orientation,show ⟪x,y⟫*moment x y 2-12/25*r^2 =
    (⟪x,y⟫-3/5*r)*moment x y 2 + 3/5*r*(moment x y 2-4/5*r) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ 3/5*r by positivity)]
  exact (add_le_add (mul_le_mul h₁ (hm.trans hu) (abs_nonneg _) (by norm_num))
    (mul_le_mul (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 3/5)) h₂
      (abs_nonneg _) (by norm_num))).trans (by norm_num)

end Kick

end Tilt

end Shooting
end Tidal

end ThreeBody.Space
