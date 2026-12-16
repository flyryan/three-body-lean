module

public import ThreeBody.SpatialAnalyticWindowLocal
public import ThreeBody.ScaleGravity
public import ThreeBody.VelocityRay

/-! # Newtonian similarity at fixed masses and fixed gravity -/
@[expose] public section
noncomputable section
open ThreeBody.Release
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact

open BoundedPair (Outcome)
open Inertia

variable {M N : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {t s a b c r : ℝ} {n : ℕ}

open Congruence
open Ejection.Cycle (labels masses)
variable {p : ℝ → ℝ} {u : ℝ}
open scoped RealInnerProductSpace
open Ejection (jacobi)
open Flyout (outerMass outer_pos)
open BoundedPair (lengthAt)
variable {x y d A w : E} {e ι : ℝ}
open Flyout (innerMass left right)
open BoundedPair (binding)
open Axial
open Multipole
variable {v z : ℝ}
open Flyout (inner_pos left_pos right_pos)
open RadialPhase (instant)

variable {q L U K₀ T ξ θ α β γ R S : ℝ} {C : Masses}

namespace ContactSeries.Lift
variable {i : Data} {ℓ k G : ℝ}
open Shooting.Inclined (total vector_eq angular_vector)
open Double (Trial)


namespace Similarity
variable {l : ℝ} {X : Trial t} {Y : Trial s}

def motion (l : ℝ) (f : ℝ → Triple3) (u : ℝ) := (l^2)⁻¹ • f (l^3*u)

lemma center (P : Triple3) : M.center (l • P)=l • M.center P := by
  simp only [Masses.center,Scale.triple]
  module

lemma energy (hl : 0<l) :
    M.energyOf ((l^2)⁻¹ • P) (l • V)=l^2*M.energyOf P V := by
  rw [Masses.energyOf,Masses.energyOf,M.scale_spread,Slice.scale_binding M _ (pow_pos hl 2)]
  ring

lemma vector (hl : 0<l) :
    total M ((l^2)⁻¹ • P) (l • V)=l⁻¹ • total M P V := by
  apply vector_eq
  intro x y
  rw [real_inner_smul_left,←angular_vector,←angular_vector]
  simp only [Masses.angular,Masses.relative,components,Scale.triple,real_inner_smul_left,
    Real.inner_apply]
  field_simp

lemma velocity (hl : 0<l) (h : HasDerivAt f V (l^3*t)) :
    HasDerivAt (motion l f) (l • V) t := by
  have hh := (Uniform.scale_deriv h).const_smul ((l^2)⁻¹)
  rw [smul_smul,show (l^2)⁻¹*l^3=l by field_simp] at hh
  exact hh

lemma acceleration (hl : 0<l) (h : HasDerivAt (deriv f) (M.accel (f (l^3*t))) (l^3*t)) :
    HasDerivAt (fun u => l • deriv f (l^3*u)) (M.accel (motion l f t)) t := by
  have hh := (Uniform.scale_deriv h).const_smul l
  rw [smul_smul,show l*l^3=(l^2)^2 by ring] at hh
  rw [motion,Slice.scale_accel M _ (pow_pos hl 2)]
  exact hh

end Similarity
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
