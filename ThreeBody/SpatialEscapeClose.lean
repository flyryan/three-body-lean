module

public import ThreeBody.SpatialEscapeLaunch
public import ThreeBody.SpaceFlyoutHitReports

/-! # An outsider initially belonging to the closest pair -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Tidal.Endpoint
open Burrau
variable {P Z : Triple3} {B C U W : E} {j L v R α β l m h γ : ℝ} {n i : ℕ}

open Flyout (left right left_pos right_pos outerMass outer_pos)
open Detection (rho innerRadius outerRadius positive_gravity)
open Ejection (separation radialSpeed radialAccel jacobi force Journey)

namespace Close
open Ejection.Line (pt Inline)
open Ejection.Recurrent (system)

/-- The outsider starts closer to C than B is to C. -/
def positions : Triple3 := (pt (5/4),pt (-(1/2)),pt (1/2))
def velocities (v : ℝ) : Triple3 := (pt v,pt 0,pt 0)

lemma ordinary : Sundman.ordinary positions := by
  rw [ordinary_edges]
  norm_num [positions,←norm_pos_iff]

lemma closer : ‖positions.1-positions.2.2‖ = 3/4 ∧ innerRadius positions = 1 := by
  norm_num [positions,innerRadius,pair]

lemma aligned (v : ℝ) : Inline positions ∧ Inline (velocities v) := by
  simp [Inline,Ejection.Frame.send,positions,velocities]

lemma energy (v : ℝ) : system.energyOf positions (velocities v) = v^2/3-61/21 := by
  norm_num [Masses.energyOf,Masses.spread,Masses.binding,Masses.relative,
    Masses.total,system,positions,velocities,real_inner_self_eq_norm_sq]
  ring

lemma offset_pos : Flyout.offset system positions = pt (5/4) := by
  ext i
  fin_cases i <;> norm_num [Flyout.offset,Flyout.right,pair,system,positions,pt]

lemma offset_vel (v : ℝ) : Flyout.offset system (velocities v) = pt v := by
  ext i
  fin_cases i <;> norm_num [Flyout.offset,Flyout.right,pair,system,velocities,pt]

lemma radius : outerRadius system positions = 5/4 := by
  rw [outerRadius,offset_pos]
  norm_num

lemma speed (v : ℝ) : Flyout.speed system positions (velocities v) = v := by
  rw [Flyout.speed,offset_pos,offset_vel,Early.outward,Ejection.Line.pt_norm]
  norm_num [dot3,pt]

lemma sizes :
    potential system (5/4) (21/20) = 2000/2059 ∧ heavy system = 1/2 ∧
    outerMass system = 2/3 ∧ Detection.gravity system = 3 ∧ pairProduct system = 1 := by
  norm_num [potential,work,light,heavy,left,right,system,outerMass,
    Detection.gravity,Masses.total,pairProduct]

lemma payment (v : ℝ) :
    spare system (21/20) (outerRadius system positions)
      (Flyout.speed system positions (velocities v)) = v^2-12000/2059 := by
  rw [spare,speed,radius,sizes.1,sizes.2.2.2.1]
  ring

end Close

end Tidal.Endpoint

end ThreeBody.Space
