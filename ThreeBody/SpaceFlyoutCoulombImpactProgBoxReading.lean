module

public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxPair

/-! # Agreement through degree twenty-three and separation at twenty-four -/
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
namespace ProofBox
open Enclosures
open Engine (num)
local infixl:65 " +ₚ " => Engine.add
local infixl:65 " -ₚ " => Engine.sub
local infixl:70 " *ₚ " => Engine.mul
local infixl:70 " /ₚ " => Engine.byNat
open Lift

variable {side : Bool} {x : Point 11} {R₀ S₀ ℓ₀ : ℝ}

lemma read_half {i : Data} (m : Input ℝ) (hm : m=input i)
    (hp : i.p=0) (hy : i.y=0) (j : Launch i M R₀ ℓ τ Q V D f)
    {k : ℕ} (hn : n ≤ k) :
    halfBatch m k n=term (chart (inertiaAt M f) τ) n := by
  rw [hm,half_exact (i:=input i) hp hy]
  exact Program.physical j.run.sight j.units.cube j.run.maximal j.run.ordinary j.state hn

lemma stationary_term {i : Data} (hp : i.p=0) (hy : i.y=0)
    (j : Launch i M R₀ ℓ τ Q V D f) (ho : n%2=1) :
    term (chart (inertiaAt M f) τ) n=0 := by
  rw [←Program.physical j.run.sight j.units.cube j.run.maximal j.run.ordinary j.state
    (le_refl n)]
  exact stationary hp hy le_rfl ho

namespace Root
variable (r₀ : Root side x)
include r₀

lemma even_high (ha : 10 ≤ n) (hb : n ≤ 22) (he : n%2=0) :
    halfBatch (firstInput x) 22 n=halfBatch (secondInput x) 22 n := by
  let k : Fin 11 := ⟨n/2-1,by omega⟩
  have hk : k.val=n/2-1 := rfl
  have hs : 10+2*(k.val-4)=n := by omega
  have h := r₀.exact_eq k
  rw [system,ite_eq_right (show k≠0 by omega),ite_eq_right (show k≠1 by omega),
    ite_eq_right (show k≠2 by omega),ite_eq_right (show k≠3 by omega),hs] at h
  exact sub_eq_zero.mp h

theorem match23 (j : Launch (datumA x) M R₀ ℓ τ Q V D f)
    (l : Launch (datumB x) N S₀ ℓ₀ τ Q' V' D' f') :
    Jet 23 (inertiaAt M f) τ (inertiaAt N f') τ := by
  rw [term_jet]
  intro n hn
  by_cases h : n<10
  · rw [j.coefficient (by omega),l.coefficient (by omega),low x h]
  by_cases ho : n%2=1
  · rw [stationary_term rfl rfl j ho,stationary_term rfl rfl l ho]
  have h₂ : n≤22 := by omega
  rw [←read_half _ (inputA x) rfl rfl j h₂,←read_half _ (inputB x) rfl rfl l h₂]
  exact r₀.even_high (by omega) h₂ (by omega)

omit r₀ in
theorem delta24 (j : Launch (datumA x) M R₀ ℓ τ Q V D f)
    (l : Launch (datumB x) N S₀ ℓ₀ τ Q' V' D' f') :
    term (chart (inertiaAt M f) τ) 24-term (chart (inertiaAt N f') τ) 24=terminal x := by
  rw [←read_half _ (inputA x) rfl rfl j (le_refl 24),
    ←read_half _ (inputB x) rfl rfl l (le_refl 24)]
  rfl

theorem split24 (j : Launch (datumA x) M R₀ ℓ τ Q V D f)
    (l : Launch (datumB x) N S₀ ℓ₀ τ Q' V' D' f') :
    ¬Jet 24 (inertiaAt M f) τ (inertiaAt N f') τ := by
  intro k
  have h := (term_jet _ _ _ _ _).mp k 24 le_rfl
  have hp := delta24 j l
  rw [h,sub_self] at hp
  have hs := r₀.strict_gap
  split at hs <;> linarith only [hp,hs]

end Root

end ProofBox

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
