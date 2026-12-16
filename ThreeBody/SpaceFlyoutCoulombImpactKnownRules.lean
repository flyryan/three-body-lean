module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownNarrow2

/-! # Necessary velocity conditions for a narrow tie -/
@[expose] public section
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

/-- Eliminate both velocity coordinates using the two linear rows.
If they vanish, both constant terms must vanish instead. -/
def Rule (l₁ l₂ n₁ n₂ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℝ) : Prop :=
  let x := n₂
  let y := -n₁
  let U := a₁*x*x+a₂*x*y+a₃*y*y
  let V := b₁*x*x+b₂*x*y+b₃*y*y
  (a₀=0 ∧ b₀=0) ∨ (l₁*n₂-l₂*n₁=0 ∧ U*a₀≤0 ∧ V*b₀≤0 ∧ U*b₀-V*a₀=0)

def rules (l₁ l₂ n₁ n₂ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : Band) : Bool :=
  let x := n₂
  let y := -n₁
  let U := a₁*x*x+a₂*x*y+a₃*y*y
  let V := b₁*x*x+b₂*x*y+b₃*y*y
  (a₀.misses || b₀.misses) &&
    ((l₁*n₂-l₂*n₁).misses || (U*a₀).above || (V*b₀).above || (U*b₀-V*a₀).misses)

lemma allowed {l₁ l₂ n₁ n₂ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℝ}
    {r₁ r₂ m₁ m₂ u₀ u₁ u₂ u₃ v₀ v₁ v₂ v₃ : Band}
    (hl₁ : r₁.contains l₁) (hl₂ : r₂.contains l₂) (hn₁ : m₁.contains n₁) (hn₂ : m₂.contains n₂)
    (ha₀ : u₀.contains a₀) (ha₁ : u₁.contains a₁) (ha₂ : u₂.contains a₂) (ha₃ : u₃.contains a₃)
    (hb₀ : v₀.contains b₀) (hb₁ : v₁.contains b₁) (hb₂ : v₂.contains b₂) (hb₃ : v₃.contains b₃)
    (h : Rule l₁ l₂ n₁ n₂ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃) :
    rules r₁ r₂ m₁ m₂ u₀ u₁ u₂ u₃ v₀ v₁ v₂ v₃ = false := by
  unfold rules
  rcases h with ⟨h₀,h₁⟩|⟨h₀,h₁,h₂,h₃⟩
  · simp only [Band.not_miss ha₀ h₀,Band.not_miss hb₀ h₁,Bool.or_self,Bool.false_and]
  apply Band.not_both
  intro _
  have hx := hn₂
  have hy := Band.negative hn₁
  have hu := Band.add (Band.add (Band.mul (Band.mul ha₁ hx) hx)
    (Band.mul (Band.mul ha₂ hx) hy)) (Band.mul (Band.mul ha₃ hy) hy)
  have hv := Band.add (Band.add (Band.mul (Band.mul hb₁ hx) hx)
    (Band.mul (Band.mul hb₂ hx) hy)) (Band.mul (Band.mul hb₃ hy) hy)
  simp only [Bool.or_eq_false_iff]
  exact ⟨⟨⟨Band.not_miss (Band.sub (Band.mul hl₁ hn₂) (Band.mul hl₂ hn₁)) h₀,
    Band.not_above (Band.mul hu ha₀) h₁⟩,Band.not_above (Band.mul hv hb₀) h₂⟩,
    Band.not_miss (Band.sub (Band.mul hu hb₀) (Band.mul hv ha₀)) h₃⟩

end Narrow

end Resolution
end ContactSeries
end Impact

end Tidal.LongRange

end ThreeBody.Space
