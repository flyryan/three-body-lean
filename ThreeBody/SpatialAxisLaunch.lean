module

public import ThreeBody.SpatialAxisForces

/-! # A one-parameter family of genuine spatial releases -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Tidal.Isosceles
open Burrau
variable {P Z : Triple3} {B C U W : E} {j L v R α β l m h γ : ℝ} {n : ℕ}

open Flyout (innerMass outerMass inner_pos outer_pos)
open Detection (innerRadius outerRadius rho positive_gravity)
open Ejection (separation radialSpeed radialAccel jacobi force Journey)
open Ejection.Line (pt flip)
open BoundedPair (lengthAt curve)

namespace Example
open BoundedPair (Tail Opening clearance)

def system : Masses := ⟨1,1,1,1,one_pos,one_pos,one_pos,one_pos⟩

def points : Triple3 := (pt 24,!₂[0,-1/2,0],!₂[0,1/2,0])
def velocities (u : ℝ) : Triple3 := (pt 1,!₂[0,0,-u/2],!₂[0,0,u/2])

lemma symmetry (u : ℝ) : Symmetric points ∧ Symmetric (velocities u) := by
  constructor <;> simp only [Symmetric,Ejection.Frame.send,Exchange.labels,points,velocities,
    Ejection.Line.flip_pt,Prod.mk.injEq] <;> constructor
  all_goals constructor
  all_goals ext i; fin_cases i <;> norm_num [Ejection.Line.flip,neg_div]

lemma inner : innerRadius points = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  norm_num [innerRadius,pair,norm3,points]

lemma sides : 24 < ‖points.2.2-points.1‖ ∧ ‖points.2.2-points.1‖ < 25 := by
  have he : ‖points.2.2-points.1‖^2 = 2305/4 := by norm_num [norm3,points,pt]
  constructor <;> nlinarith only [he,norm_nonneg (points.2.2-points.1)]

lemma ordinary : Sundman.ordinary points := by
  apply Ejection.outside_regular (show 0 < separation points from ?_) (inner.symm ▸ one_pos)
  rw [separation,equal_distances (symmetry 0).1,min_self]
  exact (by norm_num : (0:ℝ)<24).trans sides.1

lemma offset_pos : Flyout.offset system points = pt 24 := by
  ext i
  fin_cases i <;> norm_num [Flyout.offset,Flyout.right,pair,system,points,pt]

lemma offset_vel (u : ℝ) : Flyout.offset system (velocities u) = pt 1 := by
  ext i
  fin_cases i <;> norm_num [Flyout.offset,Flyout.right,pair,system,velocities,pt]; ring

lemma initial_spin (u : ℝ) : spin points (velocities u) = pt u := by
  ext i
  fin_cases i <;> norm_num [spin,moment,points,velocities,pt,pair]; ring

lemma masses :
    gm system = 2 ∧ innerMass system = 1/2 ∧ outerMass system = 2/3 ∧
    Detection.gravity system = 3 ∧ BoundedPair.binding system = 1 := by
  norm_num [gm,innerMass,outerMass,Detection.gravity,BoundedPair.binding,system,Masses.total]

lemma energy (u : ℝ) :
    system.energyOf points (velocities u) = u^2/4-2/3-2/‖points.2.2-points.1‖ := by
  rw [Masses.energyOf,Flyout.kinetic_identity,Masses.binding,
    equal_distances (symmetry u).1,
    show ‖points.2.2-points.2.1‖ = 1 from inner,offset_vel,
    Ejection.Line.pt_norm,masses.2.1,masses.2.2.1]
  norm_num [norm3,pair,velocities,system]
  ring

lemma budget (hu : |u| ≤ 1/2) :
    -(3/4) ≤ system.energyOf points (velocities u) ∧
      system.energyOf points (velocities u) < -(2/3) := by
  have hl : 0 < ‖points.2.2-points.1‖ := (by norm_num : (0:ℝ)<24).trans sides.1
  have hh := div_lt_div_of_pos_left two_pos (by norm_num : (0:ℝ)<24) sides.1
  have hk := div_lt_div_of_pos_left two_pos hl sides.2
  have hq := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs] at hq
  rw [energy]
  constructor <;> linarith only [hh,hk,sq_nonneg u,hq]

end Example

end Tidal.Isosceles

end ThreeBody.Space
