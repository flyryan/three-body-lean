module

public import ThreeBody.SpaceFlyoutCoulombImpactProgTable

/-! # Propagation of finite-table agreements -/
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
namespace Program
open Engine (num)
local infixl:65 " +ₚ " => Engine.add
local infixl:65 " -ₚ " => Engine.sub
local infixl:70 " *ₚ " => Engine.mul
local infixl:70 " /ₚ " => Engine.byNat

variable {S T₀ : Type} [Engine S] [Engine T₀]

/-- Two computations agree on the entries below n. -/
def Prefix (R : S → T₀ → Prop) (l : Table S) (k : Table T₀) (n : ℕ) :=
  ∀ i<n, Agrees R (l i) (k i)

def Selects (R : S → T₀ → Prop) (g₁ : Layer S → S) (g₂ : Layer T₀ → T₀) :=
  ∀ {r t}, Agrees R r t → R (g₁ r) (g₂ t)

namespace Sim
variable {R : S → T₀ → Prop} (A₀ : Sim R)
include A₀

lemma divide {u₁ : S} {u₂ : T₀} (n m : ℕ) (h : R u₁ u₂) :
    R (quotient u₁ n m) (quotient u₂ n m) := by
  unfold quotient
  split
  · exact A₀.by_nat _ h
  exact A₀.by_nat _ (A₀.minus (A₀.nat _) h)

lemma sum {u₁ : ℕ → S} {u₂ : ℕ → T₀} (h : ∀ i<n, R (u₁ i) (u₂ i)) :
    R (totalOf u₁ n) (totalOf u₂ n) := by
  induction n with
  | zero => exact A₀.nat 0
  | succ k ih =>
    rw [totalOf,totalOf]
    exact A₀.plus (ih (fun i hi => h i (by omega))) (h k (by omega))

variable {l : Table S} {k : Table T₀} {f₁ g₁ : Layer S → S} {f₂ g₂ : Layer T₀ → T₀}

lemma back (hp : Prefix R l k n) {i : ℕ} (hi : 0 < i) (hf : Selects R f₁ f₂) :
    R (lag l n i f₁) (lag k n i f₂) := by
  unfold lag
  split
  · exact hf (hp _ (by omega))
  exact A₀.nat _

lemma mix (hp : Prefix R l k n) (hf : Selects R f₁ f₂) (hg : Selects R g₁ g₂) :
    R (middle l n f₁ g₁) (middle k n f₂ g₂) := by
  apply A₀.sum
  intro i hi
  exact A₀.times (hf (hp _ (by omega))) (hg (hp _ (by omega)))

lemma correction (hp : Prefix R l k n) (hf : Selects R f₁ f₂) (hg : Selects R g₁ g₂) :
    R (adjust l n f₁ g₁) (adjust k n f₂ g₂) := by
  apply A₀.sum
  intro i hi
  exact A₀.times (A₀.times (A₀.nat _) (hf (hp _ (by omega)))) (hg (hp _ (by omega)))

end Sim

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
