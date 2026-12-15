module

public import ThreeBody.SpaceFlyoutKickRatio

/-! # The normalized outer distances and their potential -/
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

def size (P : Triple3) := ‖Flyout.offset mass P‖
def plus (P : Triple3) := ‖P.2.1-P.1‖ / size P
def minus (P : Triple3) := ‖P.2.2-P.1‖ / size P
def quad (P : Triple3) := ⟪pair P,Flyout.offset mass P⟫

lemma left_half : Flyout.left mass = 1/2 := by norm_num [Flyout.left,mass]
lemma right_half : Flyout.right mass = 1/2 := by norm_num [Flyout.right,mass]

lemma plus_sq (P : Triple3) :
    ‖P.2.1 - P.1‖^2 = size P^2 + ‖pair P‖^2/4 + quad P := by
  rw [norm_sub_rev,Flyout.first mass,right_half,norm_add_sq_real,real_inner_smul_right,
    real_inner_comm (pair P),norm_smul,quad,size]
  norm_num
  ring

lemma minus_sq (P : Triple3) :
    ‖P.2.2 - P.1‖^2 = size P^2 + ‖pair P‖^2/4 - quad P := by
  rw [norm_sub_rev,Flyout.second mass,left_half,norm_add_sq_real,real_inner_smul_right,
    real_inner_comm (pair P),norm_smul,quad,size]
  norm_num
  ring

lemma model (hi : 0 < separation P) (hr : 500 ≤ size P) (hx : ‖pair P‖ ≤ 11/10) :
    Sides (plus P) (minus P) := by
  have hR : 0 < size P := by linarith
  have hl : 0 < ‖P.2.1-P.1‖ := (lt_min_iff.mp hi).1
  have hu : 0 < ‖P.2.2-P.1‖ := (lt_min_iff.mp hi).2
  apply sides (d:=‖pair P‖^2/(4*size P^2)) (k:=quad P/size P^2)
    (by unfold plus;positivity) (by unfold minus;positivity) (by positivity)
  · rw [div_le_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ (by norm_num) hr 2,
      pow_le_pow_left₀ (norm_nonneg _) hx 2]
  · have hq : (quad P)^2 ≤ (‖pair P‖*size P)^2 := by
      rw [←sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
    field_simp
    linarith only [hq]
  · rw [plus,div_pow,plus_sq]
    field_simp
  rw [minus,div_pow,minus_sq]
  field_simp

lemma deviation (hi : 0 < separation P) (hr : 500 ≤ size P) (hx : ‖pair P‖ ≤ 11/10) :
    |outside mass P - 1/size P| ≤ 1/100000000 := by
  have hR : 0 < size P := by linarith
  have hl : 0 < ‖P.2.1-P.1‖ := (lt_min_iff.mp hi).1
  have hu : 0 < ‖P.2.2-P.1‖ := (lt_min_iff.mp hi).2
  have he : (outside mass P - 1/size P)*size P =
      (plus P + minus P)/2/(plus P * minus P)-1 := by
    rw [RadialPhase.outside,left_half,right_half,plus,minus]
    field_simp
    ring
  have hh := (model hi hr hx).potential
  rw [←he,abs_mul,abs_of_pos hR] at hh
  linarith only [mul_le_mul_of_nonneg_left hr (abs_nonneg (outside mass P - 1/size P)),hh]

end Kick

end Tilt

end Shooting
end Tidal

end ThreeBody.Space
