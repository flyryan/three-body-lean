module

public import ThreeBody.SpatialEscapeClose

/-! # The displaced-radius criterion fails at every allowable trial length -/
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

theorem acceptance (hv : 5/2 ≤ v) : Launch system (21/20) positions (velocities v) := by
  have hq : 25/4 ≤ v^2 := by nlinarith only [hv]
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [closer.2];norm_num
  · rw [sizes.2.1,radius];norm_num
  · rw [speed];linarith only [hv]
  · rw [payment];linarith only [hq]
  rw [energy,payment,sizes.2.2.1,sizes.2.2.2.2]
  linarith

theorem half_fails (v : ℝ) :
    ¬ BoundedPair.Reading system (system.energyOf positions (velocities v))
      (innerRadius positions) (outerRadius system positions)
      (Flyout.speed system positions (velocities v)) := by
  intro i
  have hh := i.size
  rw [closer.2,radius] at hh
  norm_num at hh

theorem fails_at_every_length (H : MaximalFlight system positions (velocities v) D f)
    (L : ℝ) : ¬ BoundedPair.Opening system (system.energyOf positions (velocities v)) L f 0 := by
  intro i
  have h := i.short
  rw [H.position,closer.2] at h
  have hi : 0 < 5/4-L := by
    have hx := i.start.far
    rw [BoundedPair.clearance,show rho system f 0 = 5/4 by
      change outerRadius system (f 0) = _
      rw [H.position,radius]] at hx
    exact hx
  have hs : radialSpeed system f 0 = v := by
    rw [radialSpeed,show deriv (jacobi system f) 0 = Flyout.offset system (velocities v)
      from (Flyout.offset_deriv _ H.velocity).deriv,jacobi,H.position]
    exact speed v
  have hb := i.bound
  rw [energy,Ejection.reserve,hs,sizes.2.2.2.1,BoundedPair.clearance,
    show rho system f 0 = 5/4 by
      change outerRadius system (f 0) = _
      rw [H.position,radius],sizes.2.2.1] at hb
  have hL : 0 < L := by linarith only [h]
  have hh := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 6)
    hi (show 5/4-L ≤ 1/4 by linarith only [h])
  linarith only [hh,hb,div_pos (BoundedPair.binding_pos system) hL]

lemma sign :
    system.energyOf positions (velocities (5/2)) < 0 ∧
    system.energyOf positions (velocities √(61/7)) = 0 ∧
    0 < system.energyOf positions (velocities 3) := by
  simp only [energy,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 61/7)]
  norm_num

end Close

end Tidal.Endpoint

end ThreeBody.Space
