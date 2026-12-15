module

public import ThreeBody.SpaceFlyoutLinkTidal

/-! # Jacobi forces and the required high-separation domain -/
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

variable {n : E}

open Tilt (mass normal base axis)

def tide := combine (1/2)
def farForce (x y : E) :=
  (3/2:ℝ) • (pull (node x y (-(1/2))) + pull (node x y (1/2)))

lemma left_node (P : Triple3) : node (pair P) (Flyout.offset mass P) (-(1/2)) = P.2.1-P.1 := by
  simpa only [Scattering.arc,Scattering.center,node,show Flyout.right mass = 1/2 by
    norm_num [Flyout.right,Tilt.mass]] using Scattering.arc_left mass P

lemma right_node (P : Triple3) : node (pair P) (Flyout.offset mass P) (1/2) = P.2.2-P.1 := by
  simpa only [Scattering.arc,Scattering.center,node,show Flyout.left mass = 1/2 by
    norm_num [Flyout.left,Tilt.mass]] using Scattering.arc_right mass P

lemma tide_eq (P : Triple3) : tide (pair P) (Flyout.offset mass P) = Bounds.field mass P := by
  rw [tide,combine,show (1:ℝ)/2-1 = -(1/2) by norm_num,left_node,right_node,Bounds.field]
  norm_num [Tilt.mass]

lemma far_eq (f : ℝ → Triple3) (t : ℝ) :
    farForce (pair (f t)) (jacobi mass f t) = Ejection.force mass f t := by
  rw [farForce,jacobi,left_node,right_node,Ejection.force,Flyout.offset_accel]
  norm_num [Tilt.mass,Masses.total,Flyout.left,Flyout.right]
  module

lemma remote (hn : ‖n‖ = 1) (hx : ‖pair P‖ ≤ 2) (hy : b+2 ≤ ⟪n,Flyout.offset mass P⟫) :
    b ≤ separation P := by
  rw [separation,←left_node,←right_node]
  exact le_min (node_bound hn hx hy (by norm_num)) (node_bound hn hx hy (by norm_num))

lemma far_change (hb : 0 < b) (hn : ‖n‖ = 1) (hx : ‖x‖ ≤ 2) (hx' : ‖x'‖ ≤ 2)
    (hy : b+2 ≤ ⟪n,y⟫) (hy' : b+2 ≤ ⟪n,y'⟫) :
    ‖farForce x y - farForce x' y'‖ ≤ 6*(‖y-y'‖ + ‖x-x'‖/2)/b^3 := by
  have hm := node_change (a:= -(1/2)) hb hn hx hx' hy hy' (by norm_num)
  have hp := node_change (a:= 1/2) hb hn hx hx' hy hy' (by norm_num)
  rw [abs_neg,abs_of_nonneg (show (0:ℝ) ≤ 1/2 by norm_num)] at hm
  rw [abs_of_nonneg (show (0:ℝ) ≤ 1/2 by norm_num)] at hp
  unfold farForce
  rw [←smul_sub,norm_smul_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2),add_sub_add_comm]
  exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hm hp))
    (by norm_num : (0:ℝ) ≤ 3/2)).trans_eq (by ring)

end Slow

end Shooting
end Tidal

end ThreeBody.Space
