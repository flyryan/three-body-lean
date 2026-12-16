module

public import ThreeBody.SpaceFlyoutCoulombOrbitDamping

/-! # Exact equations of the moving frame on every ordinary arc -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open scoped ComplexConjugate
namespace Tidal.LongRange
open Burrau
open Ejection (jacobi separation force)
open BoundedPair (lengthAt Outcome turn)
open RadialPhase (Clock Repeats)
open Average (leading torque coefficient depth minima)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {Q V P : Triple3}
  {e t T s a b c ℓ r θ γ v : ℝ} {x y w d W U A B C L : E}
  {Y X Z J g : ℝ → E} {n : ℕ}
open Ejection (Ejected Cycle.next Cycle.labels Cycle.masses)
open Sundman (kappa kappa_pos)
open Flyout (innerMass outerMass inner_pos outer_pos)
variable {h u v₀ : ℝ} {z : ℝ → Phase}

namespace BinaryEnd
open Detection (rho innerRadius outerRadius positive_gravity)
open Scattering (Tracks Decay limited fixed integrate)
open RadialPhase (instant pairing lenz central)
variable {P₁ Z₁ : Triple3} {k l δ ε η h₀ ω θ₀ : ℝ} {p q p₀ q₀ α β : ℝ → ℝ}
  {R S J₁ F G F₁ G₁ : ℝ → E}
open Scattering (axisU axisV eccS eccC BoundState driftK driftC driftS driftQ driftD)
namespace Regular
variable (j : Regular M e D f t)
include j


lemma kinetics (ho : Sundman.ordinary (f t)) :
    HasDerivAt (rel f) (velPair f t) t ∧
    HasDerivAt (velPair f) (tide M f t - gm M • pull (rel f t)) t := by
  obtain ⟨_,hf,ha⟩ := j.law.regular ho
  rw [show tide M f t - gm M • pull (rel f t) =
    pair (M.accel (f t)) from (Bounds.relative _ _).symm]
  exact ⟨pair_deriv hf.hasDerivAt,pair_deriv ha⟩

lemma vectors (ho : Sundman.ordinary (f t)) :
    HasDerivAt (first M e f)
        (rapid M f t • second M e f t + deltaU M f t) t ∧
    HasDerivAt (second M e f)
        (-rapid M f t • first M e f t + deltaV M e f t) t := by
  obtain ⟨hf,ha⟩ := j.kinetics ho
  have hv : deltaV M e f t = driftS (gm M) (rel f t) (velPair f t) (tide M f t) := by
    rw [deltaV,power,j.second_eq ho,localScale_eq j.law ho]
    rfl
  rw [j.second_eq ho,j.first_eq ho,hv]
  refine ⟨(Scattering.cos_rate (j.state ho) hf ha).congr_of_eventuallyEq ?_,
    (Scattering.sin_rate (j.state ho) hf ha).congr_of_eventuallyEq ?_⟩
  · filter_upwards [j.near,Sundman.ordinary_near j.law.cont ho] with u hu hu'
    exact hu.first_eq hu'
  · filter_upwards [j.near,Sundman.ordinary_near j.law.cont ho] with u hu hu'
    exact hu.second_eq hu'

lemma height_rate (ho : Sundman.ordinary (f t)) :
    HasDerivAt (rise M e f)
      (rapid M f t-localScale M e f t^3/gm M+deltaS M e f t) t := by
  obtain ⟨hf,ha⟩ := j.kinetics ho
  rw [deltaS,power,j.rise_eq ho,localScale_eq j.law ho]
  apply (Scattering.eccS_rate (j.state ho) hf ha).congr_of_eventuallyEq
  filter_upwards [j.near,Sundman.ordinary_near j.law.cont ho] with u hu hu'
  exact hu.rise_eq hu'

lemma scalars (ho : Sundman.ordinary (f t)) :
    HasDerivAt (rise M e f) (rapid M f t • fall M e f t + deltaS M e f t) t ∧
    HasDerivAt (fall M e f) (-rapid M f t • rise M e f t + deltaC M e f t) t := by
  constructor
  · convert! j.height_rate ho using 1
    have hx := (j.state ho).pos
    have hk := gm_pos M
    rw [smul_eq_mul,j.fall_eq ho,rapid,Scattering.omega,eccC,localScale_eq j.law ho]
    field_simp
  · obtain ⟨hf,ha⟩ := j.kinetics ho
    rw [smul_eq_mul,deltaC,power,j.rise_eq ho,localScale_eq j.law ho]
    apply (Scattering.eccC_rate (j.state ho) hf ha).congr_of_eventuallyEq
    filter_upwards [j.near,Sundman.ordinary_near j.law.cont ho] with u hu hu'
    exact hu.fall_eq hu'

lemma angle_cont (W : E) : ContinuousAt (angle M e f W) t :=
  (continuousAt_const.mul continuousAt_id).add j.continuous.2.2.1

lemma angle_rate (W : E) (ho : Sundman.ordinary (f t)) :
    HasDerivAt (angle M e f W) (rapid M f t + fault M e f W t) t := by
  convert! ((hasDerivAt_id' t).const_mul (rate M e W)).add (j.height_rate ho) using 1
  rw [fault]
  ring

end Regular

end BinaryEnd

end Tidal.LongRange

end ThreeBody.Space
