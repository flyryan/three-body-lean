module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownOdd
public import ThreeBody.SpaceFlyoutCoulombImpactKnownC19
public import ThreeBody.SpaceFlyoutCoulombImpactKnownLocation

/-! # Cubic velocity response and cancellation of its scale -/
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

namespace Narrow

def cubic (a b p q : ℝ) := (a*p*p+b*q*q)*p

namespace Location

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 6000 in
lemma row19 {d₀ : Frame} {N T D : ℝ} (j₀ : Location d₀ N T D)
    (hk : d₀.eq16=0) (h : d₀.eq19=0) :
    P12 d₀.sqU N T D*d₀.p+P13 d₀.sqU N T D*d₀.q+
      d₀.tau*cubic (P14 N) (P15 N) d₀.p d₀.q=0 := by
  have he : 73*d₀.eq19+805*d₀.p*d₀.eq16=0 := by rw [hk,h]; ring
  apply mul_left_cancel₀ j₀.pos.ne'
  rw [mul_zero,←he]
  unfold cubic P12 P13 P14 P15 Frame.eq19 Frame.eq16
  rw [Frame.total_eq j₀.sum,j₀.skew,j₀.mix,j₀.square]
  ring

end Location

namespace Moving

/-- Remove the unknown common scale of the two velocity coordinates. -/
def Relation (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ x y : ℝ) : Prop :=
  form a₁ a₂ a₃ x y*a₀≤0 ∧
    form a₁ a₂ a₃ x y*(b₀*x+b₁*y)-cubic b₂ b₃ x y*a₀=0

lemma homogeneous {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ p q τ : ℝ}
    (hτ : 0<τ) (h : a₀+τ*form a₁ a₂ a₃ p q=0)
    (k : b₀*p+b₁*q+τ*cubic b₂ b₃ p q=0) (s : ℝ) :
    Relation a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ (s*p) (s*q) := by
  have h₀ : a₀= -τ*form a₁ a₂ a₃ p q := by linarith only [h]
  have h₁ : b₀*p+b₁*q= -τ*cubic b₂ b₃ p q := by linarith only [k]
  unfold Relation
  rw [show form a₁ a₂ a₃ (s*p) (s*q)=s^2*form a₁ a₂ a₃ p q by unfold form; ring,
      show cubic b₂ b₃ (s*p) (s*q)=s^3*cubic b₂ b₃ p q by unfold cubic; ring,
      show b₀*(s*p)+b₁*(s*q)=s*(b₀*p+b₁*q) by ring,h₀,h₁]
  constructor
  · linarith only [mul_nonneg (mul_nonneg hτ.le (sq_nonneg s)) (sq_nonneg (form a₁ a₂ a₃ p q))]
  ring

lemma fixed_scale {l₁ l₂ n₁ n₂ p q : ℝ} (hu : p≠0 ∨ q≠0)
    (hl : l₁*p+l₂*q=0) (hn : n₁*p+n₂*q=0) :
    l₁*n₂-l₂*n₁=0 ∧ ∃ s : ℝ, s*p=n₂ ∧ s*q= -n₁ := by
  rcases hu with hp|hq
  · constructor
    · apply mul_left_cancel₀ hp
      linear_combination n₂*hl-l₂*hn
    refine ⟨n₂/p,div_mul_cancel₀ _ hp,?_⟩
    rw [div_mul_eq_mul_div,div_eq_iff hp]
    linear_combination hn
  constructor
  · apply mul_left_cancel₀ hq
    linear_combination l₁*hn-n₁*hl
  refine ⟨-n₁/q,?_,div_mul_cancel₀ _ hq⟩
  rw [div_mul_eq_mul_div,div_eq_iff hq]
  linear_combination -hn

end Moving
end Narrow

end Resolution

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
