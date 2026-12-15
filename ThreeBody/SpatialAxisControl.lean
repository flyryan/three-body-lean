module

public import ThreeBody.SpatialAxisLaunch

/-! # Uniform outward motion through the transition from collisions to near misses -/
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

lemma read (H : MaximalFlight system points (velocities u) D f) :
    innerRadius (f 0) = 1 ∧ rho system f 0 = 24 ∧ radialSpeed system f 0 = 1 := by
  have hu : deriv (jacobi system f) 0 = Flyout.offset system (velocities u) :=
    (Flyout.offset_deriv system H.velocity).deriv
  rw [Ejection.radialSpeed,hu,Ejection.jacobi,Detection.rho,H.position,
    offset_vel,offset_pos,Early.outward,Ejection.Line.pt_norm,inner]
  norm_num [dot3,pt]

lemma opens (H : MaximalFlight system points (velocities u) D f) (hu : |u| ≤ 1/2) :
    Opening system (system.energyOf points (velocities u)) (9/8) f 0 := by
  obtain ⟨ha,hb,hc⟩ := read H
  have hd : clearance system (9/8) f 0 = 183/8 := by rw [clearance,hb];norm_num
  refine ⟨?_,⟨?_,?_,?_⟩,?_⟩ <;>
    simp only [ha,hc,hd,Ejection.reserve,masses.2.2.1,masses.2.2.2.1,masses.2.2.2.2] <;>
    linarith only [(budget hu).2]

/-- A single estimate uniformly in the tilt velocity. -/
structure Control (u : ℝ) (D : Set ℝ) (f : ℝ → Triple3) : Prop where
  launch : MaximalFlight system points (velocities u) D f
  small : |u| ≤ 1/2
  future : Ici 0 ⊆ D
  away : ∀ t ≥ 0, 24+4/5*t ≤ rho system f t
  speed : ∀ t ≥ 0, 4/5 < radialSpeed system f t
  inside : ∀ t ≥ 0, innerRadius (f t) < 9/8
  outcome : BoundedPair.Outcome D f

theorem control (H : MaximalFlight system points (velocities u) D f) (hu : |u| ≤ 1/2) :
    Control u D f := by
  obtain ⟨v,hv,he⟩ := (opens H hu).departure (Ejection.journey H) H.flight.origin
  obtain ⟨_,hr,hs⟩ := read H
  rw [Ejection.reserve,clearance,hr,hs,masses.2.2.2.1] at hv
  have hf : 4/5 ≤ v := by nlinarith only [he.pace,hv]
  refine ⟨H,hu,he.future,?_,fun s h => hf.trans_lt (he.speed _ h),he.short,he.outcome⟩
  intro s h
  have hg := he.grows s h
  rw [hr,sub_zero] at hg
  exact (add_le_add_right (mul_le_mul_of_nonneg_right hf h) _).trans hg

namespace Control
variable (i : Control u D f)
include i

lemma times (h : 0 ≤ t) : t ∈ D := i.future h
lemma symmetric (h : 0 ≤ t) : Symmetric (f t) :=
  symmetric_flight i.launch rfl (symmetry u).1 (symmetry u).2 (i.times h)

lemma far (h : 0 ≤ t) : 22 + 4/5*t ≤ separation (f t) := by
  have hh := BoundedPair.below system (i.inside t h).le
  change rho system f t - 9/8 ≤ _ at hh
  linarith only [hh,i.away t h]

lemma outside (h : 0 ≤ t) : 0 < separation (f t) :=
  (by linarith only [h] : 0 < 22+4/5*t).trans_le (i.far h)

theorem constant (ht : t ∈ D) : BoundedPair.turn f t = pt u :=
  (turn_constant i.launch rfl (symmetry u).1 (symmetry u).2 ht).trans (initial_spin u)

lemma norm_sq (ht : t ∈ D) : ‖spin (f t) (deriv f t)‖^2 = u^2 := by
  change ‖BoundedPair.turn f t‖^2 = _
  rw [i.constant ht,Ejection.Line.pt_norm,sq_abs]

lemma safe (hu : u ≠ 0) (ht : t ∈ D) : Sundman.ordinary (f t) := by
  refine regular i.launch rfl (symmetry u).1 (symmetry u).2 ?_ ht
  rw [initial_spin,←norm_pos_iff,Ejection.Line.pt_norm]
  exact abs_pos.mpr hu

end Control
end Example

end Tidal.Isosceles

end ThreeBody.Space
