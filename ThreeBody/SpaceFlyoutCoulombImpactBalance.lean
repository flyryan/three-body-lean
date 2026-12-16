module

public import ThreeBody.SpaceFlyoutCoulombImpactConservation

/-! # The finite part measures angular momentum through a quadratic identity -/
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
open Shooting.Inclined (total angular_vector vector_eq)
open Drifting (outerSpin)
def spinSquare (M : Masses) (Q V : Triple3) := ‖total M Q V‖^2

/-- A scalar observation at collision, without a choice of units for the masses. -/
def datum (p : ℝ → ℝ) (τ β : ℝ) :=
  10*p τ*β - (deriv p τ/2)^2

def prediction (e m j x : ℝ) := 18*e*x + 8*m*√x + j

namespace Site
variable (j : Site M e D f τ)
include j


lemma radius_pos : 0 < ‖jacobi M f τ‖ := by
  have hi : 0 < inertiaAt M f τ := j.law.apart
  rw [j.inertia] at hi
  by_contra! h
  rw [le_antisymm h (norm_nonneg _)] at hi
  simp at hi

lemma exterior_at : Impact.exterior M (f τ) =
    outerMass M * Detection.gravity M / ‖jacobi M f τ‖ := by
  have hx : ‖jacobi M f τ‖ = ‖(f τ).2.2-(f τ).1‖ := by
    rw [jacobi,Flyout.offset,show pair (f τ) = 0 from norm_eq_zero.mp j.zero,
      smul_zero,sub_zero,j.same,norm_sub_rev]
  rw [Impact.exterior,RadialPhase.outside,j.same,←add_div,Flyout.split,hx,mul_one_div]

lemma outside_value :
    inertiaAt M f τ * Impact.exterior M (f τ) =
      √(Inertia.marker M) * √(inertiaAt M f τ) := by
  have hi : 0 < inertiaAt M f τ := j.law.apart
  have ho := outer_pos M
  have hv := j.radius_pos
  have hh := positive_gravity M
  rw [j.exterior_at]
  apply (sq_eq_sq₀ (mul_pos hi (div_pos (mul_pos ho hh) hv)).le
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
  rw [mul_pow (√(Inertia.marker M)),Real.sq_sqrt (Inertia.marker_pos M).le,Real.sq_sqrt hi.le,
    Inertia.marker,j.inertia]
  change _ = (Detection.gravity M)^2 * _ * _
  field_simp

lemma radial_kinetic (hs : s ∈ D) (ho : Sundman.ordinary (f s)) :
    inertiaAt M f τ * (outerMass M * ‖deriv (jacobi M f) τ‖^2) =
      dilationAt M f τ^2 + spinSquare M (f s) (deriv f s) := by
  rw [spinSquare,j.spin hs ho,norm_smul,Real.norm_of_nonneg (outer_pos M).le,j.inertia,
    j.expansion,outerSpin,mul_pow,mul_pow,moment_norm]
  ring

omit j in
lemma inner_energy (M : Masses) (e : ℝ) (f : ℝ → Triple3) (τ : ℝ) :
    innerMass M*instant M e f τ =
      e + Impact.exterior M (f τ) - outerMass M * ‖deriv (jacobi M f) τ‖^2/2 := by
  rw [instant,mul_div_cancel₀ _ (inner_pos M).ne',Impact.exterior]
  ring

theorem scalar_balance (hs : s ∈ D) (ho : Sundman.ordinary (f s)) :
    datum (inertiaAt M f) τ (finite M e f τ) =
      prediction e (√(Inertia.marker M)) (spinSquare M (f s) (deriv f s)) (inertiaAt M f τ) := by
  rw [datum,finite,exteriorDatum,inner_energy M e f τ,prediction, mul_assoc 8,
    ←j.outside_value]
  change 10 * _ * _ - dilationAt M f τ^2 = _
  linarith only [j.radial_kinetic hs ho]

end Site

end Impact

end Tidal.LongRange

end ThreeBody.Space
