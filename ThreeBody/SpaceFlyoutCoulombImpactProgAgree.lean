module

public import ThreeBody.SpaceFlyoutCoulombImpactProgStep

/-! # Compatibility of all four stages with arithmetic interpretation -/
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

namespace Sim
variable {R : S → T₀ → Prop} (sim : Sim R)
  {u₀ : Input S} {v₀ : Input T₀} {l : Table S} {k : Table T₀}
  {a₁ : Source S} {a₂ : Source T₀} {b₁ : Primary S} {b₂ : Primary T₀}
  {c₁ : Cross S} {c₂ : Cross T₀}

omit [Engine S] [Engine T₀] in
lemma choose {u u' : S} {v v' : T₀} {m k : ℕ}
    (ha : R u v) (hb : R u' v') :
    R (if m=k then u else u') (if m=k then v else v') := by
  split <;> assumption

include sim

lemma agree_source (info : Reads R u₀ v₀) (hp : Prefix R l k n) :
    SourceEq R (source u₀ l n) (source v₀ k n) := by
  constructor <;> simp only [source]
  all_goals
    repeat' first
      | apply sim.plus
      | apply sim.minus
      | apply sim.times
      | apply sim.by_nat
      | apply sim.divide
      | apply choose
      | exact sim.nat _
      | apply sim.mix hp
      | apply sim.correction hp
      | apply sim.back hp (by decide)
      | exact info.V
      | exact info.h
      | exact info.g
      | exact info.r
      | exact info.w
      | exact fun h => h.core
      | exact fun h => h.d
      | exact fun h => h.tilt
      | exact fun h => h.e
      | exact fun h => h.f
      | exact fun h => h.g
      | exact fun h => h.recoil
      | exact fun h => h.outer
      | exact fun h => h.drift
      | exact fun h => h.mean
      | exact fun h => h.a
      | exact fun h => h.p

lemma agree_primary (info : Reads R u₀ v₀) (hp : Prefix R l k n) (k₀ : SourceEq R a₁ a₂) :
    PrimaryEq R (primary u₀ l n a₁) (primary v₀ k n a₂) := by
  constructor <;> simp only [primary]
  all_goals
    repeat' first
      | apply sim.plus
      | apply sim.minus
      | apply sim.times
      | apply sim.by_nat
      | apply sim.divide
      | apply choose
      | exact sim.nat _
      | apply sim.mix hp
      | apply sim.correction hp
      | exact info.a
      | exact k₀.h
      | exact k₀.low
      | exact k₀.tilt
      | exact info.z
      | exact fun h => h.core
      | exact fun h => h.a
      | exact fun h => h.tilt
      | exact fun h => h.b
      | exact fun h => h.p

lemma agree_mixed (info : Reads R u₀ v₀) (hp : Prefix R l k n) (k₀ : SourceEq R a₁ a₂) (j₀ : PrimaryEq R b₁ b₂) :
    CrossEq R (mixed u₀ l n a₁ b₁) (mixed v₀ k n a₂ b₂) := by
  constructor <;> simp only [mixed]
  all_goals
    repeat' first
      | apply sim.plus
      | apply sim.times
      | apply sim.by_nat
      | apply sim.divide
      | apply choose
      | exact sim.nat _
      | apply sim.mix hp
      | exact k₀.i
      | exact j₀.core
      | exact info.z
      | exact k₀.tilt
      | exact info.y
      | exact k₀.recoil
      | exact k₀.outer
      | exact info.p
      | exact k₀.j
      | exact fun h => h.core
      | exact fun h => h.b
      | exact fun h => h.tilt
      | exact fun h => h.c
      | exact fun h => h.recoil
      | exact fun h => h.a
      | exact fun h => h.outer

lemma agree_completeSides (info : Reads R u₀ v₀) (hp : Prefix R l k n) (r₀ : CrossEq R c₁ c₂) :
    FinalEq R (completeSides u₀ l n c₁) (completeSides v₀ k n c₂) := by
  constructor <;> simp only [completeSides]
  all_goals
    repeat' first
      | apply sim.plus
      | apply sim.minus
      | apply sim.times
      | apply sim.by_nat
      | exact sim.nat _
      | apply sim.correction hp
      | apply sim.back hp (by decide)
      | exact r₀.c
      | exact info.r
      | exact info.w
      | exact fun h => h.a
      | exact fun h => h.b
      | exact fun h => h.sqDiff
      | exact fun h => h.drift
      | exact fun h => h.sqMean
      | exact fun h => h.mean

lemma agree_step (info : Reads R u₀ v₀) (hp : Prefix R l k n) :
    Agrees R (step u₀ l n) (step v₀ k n) := by
  have h₁ := sim.agree_source info hp
  have h₂ := sim.agree_primary info hp h₁
  have h₃ := sim.agree_mixed info hp h₁ h₂
  have h₄ := sim.agree_completeSides info hp h₃
  exact ⟨h₂.a,h₃.b,h₃.c,h₂.d,h₃.e,h₃.f,h₃.g,h₁.h,h₁.i,h₁.j,h₂.p,h₂.core,
    h₁.tilt,h₁.recoil,h₁.outer,h₄.sqMean,h₄.sqDiff,h₄.mean,h₄.drift⟩

end Sim

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
