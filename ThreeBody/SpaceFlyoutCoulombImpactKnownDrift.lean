module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownResidual

/-! # Rational constraints on the rate and two squared projection errors. -/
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

namespace Locator
open Narrow

/-- The two velocity equations determine q/p at every admissible root.
No physical times or scales occur in this ratio. -/
def slopeCoeff (k r t : ℝ) :=
  let a := meanSq k r t
  let b := quotient k r t
  (-P6 a b t (k*t))/P7 a b t (k*t)

def turnCoeff (k r t : ℝ) :=
  let a := meanSq k r t
  let b := quotient k r t
  form (P9 a b t) (P10 a b t) (P11 a b t) 1 (slopeCoeff k r t)

/-- The value of τ p² required when the residual is nonzero. -/
def demand (k r t : ℝ) := -residual k r t/turnCoeff k r t

def strain (k r t : ℝ) := (1+r/11)*(k*t-t)

def slack (k r t X : ℝ) :=
  pace k r t-quotient k r t*X*(3/2+2*slopeCoeff k r t^2/5)

def gramEven (k r t X : ℝ) :=
  let a := meanSq k r t
  let b := diffSq k r t
  let m := slopeCoeff k r t
  (1-a-b)*slack k r t X+2*strain k r t*a*b -
    quotient k r t*X*((3/2+m)^2*a+(3/2-m)^2*b)

def gramOdd (k r t X : ℝ) :=
  (1-meanSq k r t-diffSq k r t)*strain k r t+2*slack k r t X+
    2*quotient k r t*X*(9/4-slopeCoeff k r t^2)

/-- Simultaneous sign constraints on the squared speeds and Gram determinants,
after squaring with the signs retained. -/
structure Values (k r t X : ℝ) : Prop where
  speed : 0≤slack k r t X
  swing : loadSq k r t ≤ slack k r t X^2
  gram : 0≤gramEven k r t X
  projection : meanSq k r t*diffSq k r t*gramOdd k r t X^2 ≤ gramEven k r t X^2

/-- One additional test when the stationary trial fails. -/
structure Mobile (k r t : ℝ) : Prop where
  align : minor k r t=0
  positive : 0<demand k r t
  possible : Values k r t (demand k r t)

variable {k : ℝ} {d₀ : Frame}

lemma sign_pair (a b : ℝ) :
    (0≤a ∧ b^2≤a^2) ↔ (0≤a-1*b ∧ 0≤a-(-1)*b) := by
  rw [sq_le_sq]
  constructor
  · rintro ⟨ha,h⟩
    rw [abs_of_nonneg ha,abs_le] at h
    constructor <;> linarith only [h.1,h.2]
  rintro ⟨h₁,h₂⟩
  have ha : 0≤a := by linarith only [h₁,h₂]
  refine ⟨ha,?_⟩
  rw [abs_of_nonneg ha,abs_le]
  constructor <;> linarith only [h₁,h₂]

lemma Ledger.tilt (l : Ledger d₀ k r t) (z : Room k r t) (hk : 0<k) :
    d₀.tilt=slopeCoeff k r t := by
  have hu := l.locate z hk
  rw [Frame.tilt,hu.axial,hu.lateral,l.center,slopeCoeff]
  simp only [neg_div]
  exact congrArg Neg.neg (mul_div_mul_left _ _ z.time.ne')

end Locator

end Resolution
end ContactSeries
end Impact

end Tidal.LongRange

end ThreeBody.Space
