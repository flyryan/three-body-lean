module

public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxFreeExact

/-! # No rule for the sign of the total energy through order 25 -/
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
namespace Free

open Shooting.Inclined (total)

/-- The full list of coefficients through n, including all the zeros. -/
noncomputable def recorded (n : ℕ) (p : ℝ → ℝ) (t : ℝ) : Fin (n+1) → ℝ :=
  fun k => term (chart p t) k.val

lemma recorded_agrees (h : Jet 25 p t q t) (hn : n≤25) : recorded n p t=recorded n q t := by
  have hh := (term_jet p q t t 25).mp h
  exact funext fun k => hh k.val (by omega)

/-- Classification is allowed to depend arbitrarily on the contact date
and all observations. No regularity or computability assumption is made.
The domain has a known gravity constant, a known first colliding pair,
nonzero angular momentum and nonzero energy. -/
def SignTest (G : ℝ) (n : ℕ) (judge : ℝ → (Fin (n+1) → ℝ) → Prop) : Prop :=
  ∀ (M : Masses) (Q V : Triple3) (f : ℝ → Triple3) (t : ℝ),
    M.G=G → Realization M Q V f t → total M Q V≠0 → M.energyOf Q V≠0 →
      (judge t (recorded n (inertiaAt M f) t) ↔ 0 < M.energyOf Q V)

/-- No rule using up to the degree-25 coefficient gives the sign of
the total energy even in this restricted physical class. -/
theorem no_sign_test (G : ℝ) (hG : 0<G) (hn : n≤25) :
    ¬∃ judge, SignTest G n judge := by
  rintro ⟨judge,hj⟩
  obtain ⟨M,N,hM,hN,_,he⟩ := twenty_five true G hG
  obtain ⟨t,Q,V,Q',V',f,f',h⟩ := he.exists
  have hs : 0 < N.energyOf Q' V' := h.energy
  have hm : total M Q V≠0 := by
    have k := h.momentum.1.trans h.momentum.2
    intro hi
    simp [hi] at k
  have hl : total N Q' V'≠0 := by
    have k := h.momentum.1
    intro hi
    simp [hi] at k
  have hx := hj M Q V f t hM h.one hm h.negative.ne
  rw [recorded_agrees h.observations.same hn,hj N Q' V' f' t hN h.two hl hs.ne'] at hx
  exact lt_asymm h.negative (hx.mp hs)

end Free

end ProofBox

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
