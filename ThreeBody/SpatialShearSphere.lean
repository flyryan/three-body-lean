module

public import ThreeBody.SpatialShearShell

/-! # The full allowed set of velocities is a sphere in relative coordinates -/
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


def sum (V : Triple3) : E := V.1+V.2.1+V.2.2

lemma restore (V : Triple3) : V =
    ((1/3:ℝ) • sum V + (2/3:ℝ) • Flyout.offset mass V,
     (1/3:ℝ) • sum V - (1/3:ℝ) • Flyout.offset mass V - (1/2:ℝ) • pair V,
     (1/3:ℝ) • sum V - (1/3:ℝ) • Flyout.offset mass V + (1/2:ℝ) • pair V) := by
  unfold Flyout.offset sum pair
  rw [show Flyout.right mass = 1/2 by norm_num [Flyout.right,mass]]
  exact Prod.ext (by dsimp; module) (Prod.ext (by dsimp; module) (by dsimp; module))

lemma recover (h : Level p V) : V = placed p (pair V) := by
  have hs : sum V = p • base := by
    simpa [mass,sum,coast] using h.1.linear
  calc
    _ = _ := restore V
    _ = _ := by
      rw [hs,resolved h,placed_formula]
      exact Prod.ext (by dsimp; module) (Prod.ext (by dsimp; module) (by dsimp; module))

lemma width_pos (hp : 1 ≤ p) : 0 < width p := by unfold width;linarith

lemma surface_eq (hp : 1 ≤ p) (x : E) :
    Surface p x ↔ ‖x‖^2 = width p*⟪base,x⟫ := by
  have h := width_pos hp
  rw [Surface,←sq_eq_sq₀ (norm_nonneg _) (by positivity),
    norm_sub_sq_real,real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,
    sq_abs,base_norm,real_inner_comm base x]
  constructor <;> intro he <;> linarith only [he]

lemma equal_energy (hp : 1 ≤ p) (x : E) :
    mass.energyOf lineUp (placed p x) = mass.energyOf lineUp (coast p) ↔ Surface p x := by
  rw [surface_eq hp,Masses.energyOf,Masses.energyOf,Flyout.kinetic_identity,
    Flyout.kinetic_identity,placed_pair,placed_outer,coast_pair,coast_outer,smallMass,
    Shooting.Tilt.weight,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,
    norm_zero,norm_smul (-(1/1368):ℝ),mul_pow,Real.norm_eq_abs,sq_abs,width]
  constructor <;> intro he <;> linarith only [he]

lemma placed_total (p : ℝ) (x : E) :
    Shooting.Inclined.total mass lineUp (placed p x) =
    Shooting.Inclined.total mass lineUp (coast p) := by
  rw [placed,Retune.total_shift,Retune.torque,vector_pair,vector_outer,smallMass,
    Shooting.Tilt.weight,moment_scale,area_right]
  module

theorem level_iff (hp : 1 ≤ p) :
    Level p V ↔ Surface p (pair V) ∧ V = placed p (pair V) := by
  constructor
  · intro h
    have he := h.1.energy
    exact ⟨(equal_energy hp _).mp (by rwa [←recover h]),recover h⟩
  rintro ⟨hs,h⟩
  rw [h]
  have hc : mass.center (placed p (pair V)) = mass.center (coast p) :=
    Retune.shift_center mass _ _ _
  refine ⟨⟨hc,by rw [←mass_center,←mass_center,hc],(equal_energy hp _).mpr hs,
    placed_total _ _,fun u w => by rw [angular_vector,angular_vector,placed_total]⟩,?_⟩
  rw [dot,placed_pair,placed_outer,inner_add_right,real_inner_smul_right,
    real_inner_smul_right,real_inner_self_eq_norm_sq,base_norm]
  ring

end Example

end Tidal.Shear

end ThreeBody.Space
