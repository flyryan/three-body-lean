module

public import ThreeBody.SpaceFlyoutCoulombOrbitAmplitude

/-! # Two scalar combinations convert the inverse fit into physical phase and scaled length -/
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
open BoundedPair (binding)

def fromFitAxis (a k e : ℝ) := k/(2*(a-2*e))
def fromFitRate (a k e : ℝ) := 2*√(a-2*e)^3/k

lemma reduced_binding (M : Masses) : binding M = gm M * innerMass M := by
  rw [←Channel.mass_identity M,mul_div_cancel₀ _ (gm_pos M).ne']

namespace Ray
variable (j : Ray M e D f W)
include j


lemma binding_rate :
    Echo.leading M W - 2*e = innerMass M * scale M e W ^ 2 := by
  have hm := inner_pos M
  rw [j.scale_sq,level,Echo.leading]
  field_simp
  ring

lemma axis_eq :
    axis M e W = binding M / (Echo.leading M W-2*e) := by
  rw [j.binding_rate,reduced_binding,axis]
  have hm := inner_pos M
  have hl := j.positive
  field_simp

lemma read_axis :
    fromFitAxis (Echo.leading M W) (Echo.coefficient M) e =
      √(innerMass M)*axis M e W := by
  rw [fromFitAxis,Echo.coefficient,j.axis_eq]
  have hm := sub_pos.mpr j.bound
  field_simp

lemma read_rate :
    fromFitRate (Echo.leading M W) (Echo.coefficient M) e = rate M e W := by
  have hm := inner_pos M
  have hs := Real.sqrt_pos.mpr hm
  have hl := j.positive
  have hg := gm_pos M
  rw [fromFitRate,j.binding_rate,Real.sqrt_mul hm.le,Real.sqrt_sq hl.le,
    Echo.coefficient,reduced_binding,rate,mul_pow,pow_succ (√(innerMass M)) 2,Real.sq_sqrt hm.le]
  field_simp

lemma measured_law (h : Prediction M e W f X) :
    ∃ δ θ, RadiusLaw (fromFitAxis (Echo.leading M W) (Echo.coefficient M) e)
      (fromFitRate (Echo.leading M W) (Echo.coefficient M) e) δ θ (Echo.wave M X) := by
  obtain ⟨δ,θ,ho⟩ := profile_radius j h
  rw [j.read_axis,j.read_rate]
  exact ⟨δ,θ,ho.scale_by (Real.sqrt_pos.mpr (inner_pos M))⟩

end Ray

end BinaryEnd

end Tidal.LongRange

end ThreeBody.Space
