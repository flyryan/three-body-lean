module

public import ThreeBody.SpatialAverageAngle

/-! # A uniform numerical interval for the limiting closest approach constant -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Average
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt)
open RadialPhase (Linear Repeats profile)
variable {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3}
  {x y w d W U A B C : E} {L v l h θ : ℝ}

open Shooting.Tilt (Chosen initial mass)
variable {p v : ℝ}
open Shooting.Tilt (axis base axis_norm base_norm)
variable (g : Chosen v k D f) (m : Match v f (mass.energyOf initial (Shooting.Tilt.velocity v k)) l θ W d)

lemma arithmetic (ha : 495/1000 ≤ a ∧ a ≤ 502/1000)
    (hb : 591/1000 ≤ b ∧ b ≤ 609/1000) (hc : 783/1000 ≤ c ∧ c ≤ 817/1000)
    (hr : 139/140 ≤ r ∧ r ≤ 141/140) :
    41/100 ≤ 15/4*a^2*b*c/r^5 ∧ 15/4*a^2*b*c/r^5 ≤ 488/1000 := by
  have aa : 0 < a := (by norm_num : (0:ℝ) < 495/1000).trans_le ha.1
  have bb : 0 < b := (by norm_num : (0:ℝ) < 591/1000).trans_le hb.1
  have cc : 0 < c := (by norm_num : (0:ℝ) < 783/1000).trans_le hc.1
  have rr : 0 < r := (by norm_num : (0:ℝ) < 139/140).trans_le hr.1
  constructor
  · refine le_trans (b:=15/4*(495/1000)^2*(591/1000)*(783/1000)/(141/140)^5) (by norm_num) ?_
    gcongr <;> first | exact ha.1 | exact hb.1 | exact hc.1 | exact hr.2
  refine le_trans (b:=15/4*(502/1000)^2*(609/1000)*(817/1000)/(139/140)^5) ?_ (by norm_num)
  gcongr <;> first | exact ha.2 | exact hb.2 | exact hc.2 | exact hr.1

lemma formula (ha : 495/1000 ≤ a ∧ a ≤ 502/1000)
    (hb : 591/1000 ≤ ⟪y,d⟫ ∧ ⟪y,d⟫ ≤ 609/1000)
    (hr : 139/140 ≤ ‖y‖ ∧ ‖y‖ ≤ 141/140) :
    ‖coefficient mass a y d‖ = 15/4*a^2*⟪y,d⟫*‖moment d y‖/‖y‖^5 := by
  have aa : 0 < a := (by norm_num : (0:ℝ) < 495/1000).trans_le ha.1
  have bb : 0 < ⟪y,d⟫ := (by norm_num : (0:ℝ) < 591/1000).trans_le hb.1
  have rr : 0 < ‖y‖ := (by norm_num : (0:ℝ) < 139/140).trans_le hr.1
  rw [coefficient,norm_smul,Real.norm_eq_abs]
  norm_num [mass,abs_of_pos bb,abs_of_pos aa,abs_mul,abs_div]
  ring

include g m in
theorem uniform_depth :
    1/25 ≤ v^6 * depth mass (2/l^2) W d ∧ v^6 * depth mass (2/l^2) W d ≤ 3/50 := by
  have hy := scaled_norm g m
  have hu := m.tilt.unit
  have hb := orientation hu (rescaled_direction g m) (line g m)
  have ha := axis_bound g m
  obtain ⟨h₁,h₂⟩ := arithmetic ha hb (perpendicular hu hy hb) hy
  rw [←depth_scale mass (zero_lt_one.trans_le g.fast),depth,formula ha hb hy,
    show gm mass = 2 by norm_num [gm,mass]]
  constructor <;> nlinarith only [h₁,h₂]

end Tidal.Average

end ThreeBody.Space
