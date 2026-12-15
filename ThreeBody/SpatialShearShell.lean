module

public import ThreeBody.SpatialShearProfile

/-! # All velocities with the same momentum, angular momentum, energy and expansion rate -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shear
open Burrau
open Flyout (innerMass outerMass inner_pos outer_pos)
open Shooting.Inclined (total angular_vector)
open BoundedPair (Tail Trial Outcome turn lengthAt clearance)
open Ejection (jacobi separation radialSpeed)
open Detection (innerRadius rho)
open RadialPhase (Leg lenz reaction response)
open LongRange (Contacts RepeatTest moment_scale moment_add moment_self)
open Average (area_right)
open Beyond (combined ratio outer)
variable {M : Masses} {Q V P Z : Triple3} {X Y : ℝ → E}
  {x y z u w K N : E} {D : Set ℝ} {f : ℝ → Triple3}
  {p q t s r T e v L a b c d j k S A B R σ : ℝ}

namespace Example
open Shooting.Tilt (mass base normal base_norm normal_norm weight gravity)
open Retune (Same shift shift_pair shift_outer)


def placed (p : ℝ) (x : E) := shift mass (coast p) x ((-(1/1368):ℝ) • x)
def width (p : ℝ) := 2736/1403569*p

/-- A sphere with poles at zero and width times the unit vector of the line. -/
def Surface (p : ℝ) (x : E) : Prop :=
  ‖x-(width p/2) • base‖ = width p/2

/-- The exact integrals of the radial launch, and half the initial
time derivative of the moment of inertia about the center of mass. -/
def Level (p : ℝ) (V : Triple3) : Prop :=
  Same mass lineUp (coast p) V ∧ mass.relative lineUp V = 684*p

lemma placed_pair (p : ℝ) (x : E) : pair (placed p x) = x := by
  rw [placed,shift_pair,coast_pair,zero_add]

lemma placed_outer (p : ℝ) (x : E) : Flyout.offset mass (placed p x) =
    p • base + (-(1/1368):ℝ) • x := by
  rw [placed,shift_outer,coast_outer]

lemma placed_formula (p : ℝ) (x : E) :
    placed p x = (p • base + (-(1/2052):ℝ) • x,
      (-(2051/4104):ℝ) • x, (2053/4104:ℝ) • x) := by
  unfold placed shift coast centered Masses.center
  norm_num [Flyout.right,mass,Masses.total]
  refine ⟨?_,?_,?_⟩ <;> module

lemma home (p : ℝ) : Shooting.Inclined.total mass lineUp (coast p) = 0 := by
  simpa only [initial_zero] using total_zero p 0

lemma resolved (hp : Level p V) :
    Flyout.offset mass V = p • base + (-(1/1368):ℝ) • pair V := by
  let z := Flyout.offset mass V - (p • base + (-(1/1368):ℝ) • pair V)
  have hh := hp.2
  rw [dot] at hh
  have hz : ⟪base,z⟫ = 0 := by
    unfold z
    rw [inner_sub_right,inner_add_right,real_inner_smul_right,
      real_inner_smul_right,real_inner_self_eq_norm_sq,base_norm]
    linarith only [hh]
  have hc := hp.1.rotation.trans (home p)
  rw [Shooting.Inclined.total,spin,smallMass,Shooting.Tilt.weight,vector_pair,vector_outer,
    moment_scale] at hc
  have hu : moment base z = 0 := by
    have hs : z = Flyout.offset mass V +
        (-1:ℝ) • (p • base + (-(1/1368):ℝ) • pair V) := by simp [z,sub_eq_add_neg,add_comm]
    rw [hs,moment_add,area_right,moment_add,area_right,moment_self,smul_zero,
      zero_add,area_right]
    have ht := congrArg (fun x : E => (1/684:ℝ) • x) hc
    rw [smul_zero] at ht
    rw [←ht]
    module
  have h := moment_norm base z
  rw [hu,hz,base_norm,norm_zero] at h
  apply sub_eq_zero.mp
  exact (show z = 0 from norm_eq_zero.mp (by nlinarith only [h]))

end Example

end Tidal.Shear

end ThreeBody.Space
