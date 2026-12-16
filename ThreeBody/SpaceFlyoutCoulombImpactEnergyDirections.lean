module

public import ThreeBody.SpaceFlyoutCoulombImpactEnergyOrbit
public import ThreeBody.SpaceFlyoutCoulombImpactActual

/-! # Prescribing arbitrary aspect with nonzero transverse velocity -/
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
open Flyout (innerMass outerMass inner_pos outer_pos)
open BoundedPair (binding binding_pos)
open RadialPhase (instant pairing)
open Detection (rho innerRadius outerRadius positive_gravity)
namespace Impact
variable {u h τ κ μ α β σ γ₀ η δ ι ω ε c₀ a₀ c₁ α₀ α₁ β₀ β₁ : ℝ}
  {q p q₁ p₁ ψ ρ ν ψ₁ F G φ : ℝ → ℝ}
  {N : Masses} {D' : Set ℝ} {f' : ℝ → Triple3} {e' : ℝ} {Q' V' : Triple3} {z : ℝ → Phase}
variable {c₂ c₃ s₀ s₁ s₂ s₃ ξ ζ χ η₀ : ℝ}
open Flyout (left right)
open Multipole
namespace ContactSeries
namespace PairEnergy
open Fork (Actual)
/-- A unit spectator and a transverse normalized velocity. The third
axis is orthogonal to both directions for every input z. -/
def pole : E := !₂[1,0,0]
def ray (z : ℝ) : E := !₂[z,√(1-z^2),0]
def speed (v : ℝ) : E := !₂[0,0,√v]


lemma pole_length : ‖pole‖=1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  simp [norm3,pole]

lemma ray_unit (hs : a^2 ≤ 1) : ‖ray a‖=1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  simp [norm3,ray,Real.sq_sqrt (sub_nonneg.mpr hs)]

lemma speed_sq (hv : 0<v) : ‖speed v‖^2=v := by
  simp [norm3,speed,Real.sq_sqrt hv.le]

lemma dot (a : ℝ) : ⟪pole,ray a⟫=a := by simp [dot3,pole,ray]
lemma side (v : ℝ) : ⟪pole,speed v⟫=0 := by simp [dot3,pole,speed]
lemma normal (v a : ℝ) : ⟪speed v,ray a⟫=0 := by simp [dot3,ray,speed]

lemma nonzero (hv : 0<v) : outerMass M • moment pole (speed v) ≠ 0 := by
  apply smul_ne_zero (outer_pos M).ne'
  intro h
  have bad := congrArg (fun x : E => x 1) h
  simp [pole,speed,moment,(Real.sqrt_pos.mpr hv).ne'] at bad

end PairEnergy

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
