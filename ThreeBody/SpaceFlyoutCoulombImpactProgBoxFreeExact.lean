module

public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxFreeWitness
public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxFreeOpposite
public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxFreeComparable

/-! # Energy sign ambiguity through degree 25 at one binary collision -/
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

/-- Agreement through 25 at fixed gravity with different conserved
quantities. With side = true the total energies have opposite signs.
With side = false they are both negative and every individual mass
is between 10 and 77 percent of its system's total. -/
theorem twenty_five (side : Bool) (G : ℝ) (hG : 0<G) :
    ∃ M N : Masses, M.G=G ∧ N.G=G ∧ Ranges side M N ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ Q V Q' V' f f', Witness side M N Q V Q' V' f f' t := by
  have ok : ∃ x, Root side x := by
    cases side
    · exact Comparable.exists_root
    exact Opposite.exists_root
  obtain ⟨_,h⟩ := ok
  exact h.provide hG

/-- Opposite signs of the centered total energy with the same scalar
measurement through order 25. Even the identity of the colliding pair
and the value of the gravity constant are shared. -/
theorem opposite_energy (G : ℝ) (hG : 0<G) :
    ∃ (M N : Masses) (t : ℝ) (Q V Q' V' : Triple3) (f f' : ℝ → Triple3),
      0<t ∧ M.G=G ∧ N.G=G ∧
      100000*M.m₁ < M.total ∧ M.m₃<M.m₁ ∧ M.m₁<M.m₂ ∧
      N.total<10*N.m₁ ∧ N.m₁<N.m₃ ∧ N.m₃<N.m₂ ∧
      MaximalFlight M Q V univ f ∧ MaximalFlight N Q' V' univ f' ∧
      Sundman.ordinary Q ∧ Sundman.ordinary Q' ∧
      (∀ s∈Ico 0 t, Sundman.ordinary (f s) ∧ Sundman.ordinary (f' s)) ∧
      lengthAt f t=0 ∧ lengthAt f' t=0 ∧
      inertiaAt M f t=1 ∧ inertiaAt N f' t=1 ∧
      deriv (inertiaAt M f) t=0 ∧ deriv (inertiaAt N f') t=0 ∧
      M.energyOf Q V<0 ∧ 0<N.energyOf Q' V' ∧
      0 < ‖total N Q' V'‖^2 ∧ ‖total N Q' V'‖^2 < ‖total M Q V‖^2 ∧
      Jet 25 (inertiaAt M f) t (inertiaAt N f') t ∧
      ¬Jet 26 (inertiaAt M f) t (inertiaAt N f') t ∧
      ∃ c : ℝ, -1288718 < c*10^15 ∧ c*10^15 < -1288717 ∧
        Tendsto (fun s => (inertiaAt M f s-inertiaAt N f' s)/|s-t|^(26/3:ℝ))
          (𝓝[≠] t) (𝓝 c) := by
  obtain ⟨M,N,hM,hN,hm,hl⟩ := twenty_five true G hG
  obtain ⟨t,Q,V,Q',V',f,f',k⟩ := hl.exists
  obtain ⟨c,hc,hc'⟩ := k.observations.limit
  have jm := hm.ordering
  have he := k.energy
  rw [ite_eq_left (show true=true from rfl)] at jm he
  refine ⟨M,N,t,Q,V,Q',V',f,f',k.one.positive,hM,hN,jm.1,jm.2.1,jm.2.2.1,
    hm.second.1.1,jm.2.2.2.1,jm.2.2.2.2,k.one.maximal,k.two.maximal,k.one.ordinary,k.two.ordinary,
    fun s hs => ⟨k.one.before s hs,k.two.before s hs⟩,k.one.hit,k.two.hit,
    k.one.size,k.two.size,k.one.slope,k.two.slope,k.negative,he,k.momentum.1,k.momentum.2,
    k.observations.same,k.observations.split,c,?_,?_,hc'⟩ <;>
    norm_num [lastFloor,reached] at hc ⊢ <;> linarith

/-- A second example avoiding extreme mass fractions, even when both
energies are known to be strictly negative. -/
theorem moderate_masses (G : ℝ) (hG : 0<G) :
    ∃ M N : Masses, M.G=G ∧ N.G=G ∧ Moderate M ∧ Moderate N ∧
      M.m₃<M.m₂ ∧ M.m₂<M.m₁ ∧ N.m₃<N.m₂ ∧ N.m₂<N.m₁ ∧
      3*M.total < 4*M.m₁ ∧ 3*N.m₁ < 2*N.total ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ Q V Q' V' f f',
        Realization M Q V f t ∧ Realization N Q' V' f' t ∧
        M.energyOf Q V < N.energyOf Q' V' ∧ N.energyOf Q' V' < 0 ∧
        0 < ‖total N Q' V'‖^2 ∧ ‖total N Q' V'‖^2 < ‖total M Q V‖^2 ∧
        Jet 25 (inertiaAt M f) t (inertiaAt N f') t ∧
        ¬Jet 26 (inertiaAt M f) t (inertiaAt N f') t := by
  obtain ⟨M,N,hM,hN,hm,hl⟩ := twenty_five false G hG
  have jm := hm.ordering
  simp only [Bool.false_eq_true,ite_false] at jm
  obtain ⟨ha,hb,hc,hd,he⟩ := jm
  refine ⟨M,N,hM,hN,ha,hm.second,hb,hc,hd,he,?_,hm.second_small.1,?_⟩
  · exact hm.first_large.elim id (fun h => by linarith only [h,hc])
  filter_upwards [hl] with t ht
  obtain ⟨Q,V,Q',V',f,f',k⟩ := ht
  exact ⟨Q,V,Q',V',f,f',k.one,k.two,k.ordered,by simpa using k.energy,k.momentum.1,
    k.momentum.2,k.observations.same,k.observations.split⟩

end Free

end ProofBox

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
