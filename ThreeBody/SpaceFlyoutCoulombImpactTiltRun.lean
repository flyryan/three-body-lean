module

public import ThreeBody.SpaceFlyoutCoulombImpactTiltPhysical

/-! # Global realization with a shared contact clock and common integrals -/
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
open Shooting.Inclined (total vector_eq angular_vector)
open Fork (Actual)
variable {R : ℝ} {i₀ : Data}

/-- All-time ordinary or regularized motion. The first positive collision
is between bodies two and three. Energy and the full angular momentum
vector agree, even when the masses do not. -/
structure RunAt (M : Masses) (Q V : Triple3) (f : ℝ → Triple3) (t : ℝ) : Prop where
  maximal : MaximalFlight M Q V univ f
  ordinary : Sundman.ordinary Q
  same_energy : M.energyOf Q V=energy
  same_spin : total M Q V=angular
  positive : 0<t
  first : ∀ s∈Ico 0 t, Sundman.ordinary (f s)
  contact : Sight M energy univ f t ray
  size : inertiaAt M f t=1
  stopped : deriv (inertiaAt M f) t=0

namespace Setting
variable (j₀ : Setting M R ℓ i₀) (k : Actual M energy t (point R) (velocity R) ray Q V D f)
include j₀ k

theorem complete : D=univ := by
  by_contra h
  apply angular_ne
  rw [←j₀.spin k]
  apply vector_eq
  intro x y
  rw [←angular_vector,inner_zero_left]
  by_contra h'
  exact h (k.maximal.all x y h')

theorem start : RunAt M Q V f t := by
  have hd := j₀.complete k
  subst D
  refine ⟨k.maximal,k.ordinary,k.total,j₀.spin k,k.positive,fun s hs => (k.before s hs).2,
    k.sight,?_,?_⟩
  · rw [k.sight.inertia,k.place,length j₀.far,j₀.weight]
  have h := k.sight.expansion
  rw [k.place,k.rate,side,mul_zero,dilationAt] at h
  linarith only [h]

omit j₀ k in
theorem provide (h : Setting M R ℓ i₀) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∃ Q V f,
      RunAt M Q V f s ∧ ∀ n≤20, term (chart (inertiaAt M f) s) n=i₀.coefficient n := by
  have hx : 0<‖point R‖ := by rw [length h.far]; exact h.far
  filter_upwards [Fork.actual M energy hx (velocity R) unit] with s hs
  obtain ⟨_,_,_,_,k₀⟩ := hs
  exact ⟨_,_,_,h.start k₀,fun _ hn => h.polynomial k₀ hn⟩

end Setting

end Tilted

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
