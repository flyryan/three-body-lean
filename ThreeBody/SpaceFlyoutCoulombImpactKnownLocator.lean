module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownStandard

/-! # Eliminating the two squared angles by a positive determinant -/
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
namespace Resolution

/- A degree-ten eliminant. The argument k is the curvature of the
mass split and r is the exterior mass offset. No divisions appear in
the polynomial or in the three determinant expressions. -/
namespace Locator
section
variable {S : Type} [CommRing S]

def det (k t : S) := 2268-450*t-50000*t^2+52500*k*t^3

def large (k r t : S) :=
  63-63*r-(4215+375*r)*t+(525*k*r+7575*k-7500)*t^2+4500*k*t^3

def small (k r t : S) :=
  2575+125*r-(525*k*r+7575*k+7500)*t+18000*k*t^2

def test (k r t : S) :=
  278784*(4*k-3)^3*t^4*large k r t*det k t-25*(small k r t)^2*r^2

end

def meanSq (k r t : ℝ) := large k r t/det k t

def diffSq (k r t : ℝ) := t*small k r t/det k t

variable {k : ℝ}

lemma det_pos (ht : 0<t) (hu : t<1/16) (hk : 0<k) : 0<det k t := by
  unfold det
  have hh : 0<52500*k*t^3 := by positivity
  nlinarith only [ht,hu,hh]

lemma solve {a b : ℝ} (h : det k t≠0)
    (h₁ : (36-150*t)*a+(36-50*t)*b=1-r-30*t)
    (h₂ : (125-525*k*t)*t*a+(63+(375-525*k*t)*t)*b=(75-225*k*t)*t) :
    a=meanSq k r t ∧ b=diffSq k r t := by
  unfold meanSq diffSq
  constructor <;> apply (eq_div_iff h).mpr
  · unfold large det
    linear_combination (63+(375-525*k*t)*t)*h₁-(36-50*t)*h₂
  unfold small det
  linear_combination (36-150*t)*h₂-(125-525*k*t)*t*h₁

lemma root (ht : t≠0) (h : det k t≠0)
    (he : 278784*meanSq k r t*(4*(k*t^2)-3*(-t)^2)^3=25*(diffSq k r t)^2*r^2) :
    test k r t=0 := by
  unfold meanSq diffSq at he
  unfold test
  field_simp at he
  linear_combination he

end Locator

end Resolution

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
