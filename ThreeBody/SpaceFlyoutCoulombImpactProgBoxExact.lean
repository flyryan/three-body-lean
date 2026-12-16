module

public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxWitness
public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxPositive
public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxNegative

/-! # Identical scalar collision measurements through degree twenty-three -/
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
open Shooting.Inclined (total)

/-- Two examples of sharp separation at degree 24 with all orders
up to and including 23 identical. The Boolean indicates the sign of
the inner mass difference. The common contact date may be any sufficiently
small positive number. No solver, root or enclosure is assumed. -/
theorem twenty_three (side : Bool) (G : ℝ) (hG : 0<G) :
    ∃ M N : Masses, M.G=G ∧ N.G=G ∧ Ranges side M N ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ Q V Q' V' f f', Witness side M N Q V Q' V' f f' t := by
  have ok : ∃ x, Root side x := by
    cases side
    · exact Negative.exists_root
    exact Positive.exists_root
  obtain ⟨_,h⟩ := ok
  exact h.provide hG

/-- A statement in terms of the ordinary launches and measured inertia
alone. The two mass lists are not proportional even after permutation.
Each trajectory is global in the regularized sense. -/
theorem ambiguity (G : ℝ) (hG : 0<G) :
    ∃ (M N : Masses) (t : ℝ) (Q V Q' V' : Triple3) (f f' : ℝ → Triple3),
      0<t ∧ M.G=G ∧ N.G=G ∧
      M.total < 1000*M.m₁ ∧ 2*M.m₁ < M.total ∧ 999*N.total < 1000*N.m₁ ∧
      100000*M.m₃ < M.m₂ ∧ N.m₃ < N.m₂ ∧ N.m₂ < 2*N.m₃ ∧
      MaximalFlight M Q V univ f ∧ MaximalFlight N Q' V' univ f' ∧
      Sundman.ordinary Q ∧ Sundman.ordinary Q' ∧
      (∀ s∈Ico 0 t, Sundman.ordinary (f s) ∧ Sundman.ordinary (f' s)) ∧
      lengthAt f t=0 ∧ lengthAt f' t=0 ∧
      inertiaAt M f t=1 ∧ inertiaAt N f' t=1 ∧
      deriv (inertiaAt M f) t=0 ∧ deriv (inertiaAt N f') t=0 ∧
      M.energyOf Q V<0 ∧ M.energyOf Q V=N.energyOf Q' V' ∧
      total M Q V≠0 ∧ total M Q V=total N Q' V' ∧
      Jet 23 (inertiaAt M f) t (inertiaAt N f') t ∧
      ¬Jet 24 (inertiaAt M f) t (inertiaAt N f') t ∧
      ∃ c : ℝ, -2099150 < c*10^15 ∧ c*10^15 < -2099149 ∧
        Tendsto (fun s => (inertiaAt M f s-inertiaAt N f' s)/(s-t)^8) (𝓝[≠] t) (𝓝 c) := by
  obtain ⟨M,N,hM,hN,hm,hl⟩ := twenty_three true G hG
  obtain ⟨t,Q,V,Q',V',f,f',k⟩ := hl.exists
  obtain ⟨c,hc,hc'⟩ := k.observations.limit
  have jm := hm.pair
  rw [ite_eq_left (show true=true from rfl)] at jm
  refine ⟨M,N,t,Q,V,Q',V',f,f',k.one.positive,hM,hN,hm.lower,hm.upper,hm.extreme,
    jm.1,jm.2.1,jm.2.2,k.one.maximal,k.two.maximal,k.one.ordinary,k.two.ordinary,
    fun s hs => ⟨k.one.before s hs,k.two.before s hs⟩,k.one.hit,k.two.hit,
    k.one.size,k.two.size,k.one.slope,k.two.slope,k.negative,k.same_energy,k.spin,
    k.same_spin,k.observations.same,k.observations.split,c,?_,?_,hc'⟩ <;>
    norm_num [lastFloor,reached] at hc ⊢ <;> linarith

end ProofBox

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
