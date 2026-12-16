module

public import ThreeBody.SpaceFlyoutCoulombImpactTiltGeometry

/-! # Turning the two contact states into physical readings -/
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
namespace Tilted
open Shooting.Inclined (total)
open Fork (Actual)

namespace Setting
variable {R : ℝ} {i₀ : Data} (j₀ : Setting M R ℓ i₀)
  (k : Actual M energy t (point R) (velocity R) ray Q V D f)
include j₀ k

lemma spin : total M Q V=angular := by
  have h := k.sight.spin k.maximal.flight.origin
    (show Sundman.ordinary (f 0) by rw [k.maximal.position];exact k.ordinary)
  rwa [k.maximal.position,k.maximal.velocity.deriv,Drifting.outerSpin,
    k.place,k.rate,fixed_angular j₀.weight] at h

lemma inner : innerMass M*instant M energy f t=inside := by
  rw [Site.inner_energy,k.sight.exterior_at,k.place,k.rate,length j₀.far,squared_speed]
  have hr := j₀.far
  have hg : outerMass M*Detection.gravity M/R=g₀ := by
    rw [←j₀.full,Detection.gravity]
    field_simp
    linear_combination (M.G*M.total)*j₀.weight
  rw [hg,←mul_assoc,j₀.weight,energy]
  ring

lemma coefficient_a : 9*instant M energy f t/(5*ℓ^2)=a₂ := by
  have hl := lead_pos j₀.cube
  rw [div_eq_iff (by positivity : 5*ℓ^2≠0)]
  apply mul_left_cancel₀ (inner_pos M).ne'
  have hi := j₀.inner k
  rw [inside,←j₀.cusp] at hi
  linarith only [hi]

lemma state :
    snapshot M ℓ (instant M energy f t) (jacobi M f t) (deriv (jacobi M f) t) ray = i₀ := by
  have hr := j₀.far
  rw [k.place,k.rate,snapshot,length hr,squared_speed,direction,transverse,side,
    j₀.weight,j₀.cusp,j₀.full,j₀.coefficient_a k,zero_div,zero_div,
    mul_div_cancel_left₀ _ hr.ne',mul_div_cancel_left₀ _ (pow_pos hr 2).ne']
  exact j₀.values.symm

lemma polynomial (hn : n≤20) :
    term (chart (inertiaAt M f) t) n=i₀.coefficient n := by
  rw [observed k.sight j₀.cube k.maximal k.ordinary hn,j₀.state k]

end Setting

end Tilted

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
