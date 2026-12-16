module

public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxObservation
public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxRanges

/-! # Two synchronized global motions realizing a root -/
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
open Shooting.Inclined (total)
open Double (Trial)

variable {side : Bool} {x : Point 11} {R₀ S₀ ℓ₀ : ℝ}

/-- The motion starts ordinarily and is defined for all real times,
with binary regularization. At its first positive contact the second
and third bodies meet. The size is one and its ordinary slope vanishes. -/
structure Realization (M : Masses) (Q V : Triple3) (f : ℝ → Triple3) (t : ℝ) : Prop where
  maximal : MaximalFlight M Q V univ f
  positive : 0<t
  ordinary : Sundman.ordinary Q
  before : ∀ s∈Ico 0 t, Sundman.ordinary (f s)
  hit : lengthAt f t=0
  size : inertiaAt M f t=1
  slope : deriv (inertiaAt M f) t=0

noncomputable def Realization.trial (j : Realization M Q V f t) : Trial t :=
  ⟨M,Q,V,univ,f,j.maximal,mem_univ t⟩

lemma realization {i : Data} (j : Launch i M R₀ ℓ t Q V univ f)
    (hi : i.I=1) (hp : i.p=0) : Realization M Q V f t := by
  refine ⟨j.run.maximal,j.run.positive,j.run.ordinary,fun s hs => (j.run.before s hs).2,
    j.run.sight.zero,?_,?_⟩
  · rw [j.run.sight.inertia,j.run.place,Lift.length j.units.far,j.units.weight,hi]
  have h := j.run.sight.expansion
  rw [j.run.place,j.run.rate,Lift.radial,hp,mul_zero,dilationAt] at h
  linarith only [h]

/-- The two explanations have the same negative centered energy, the
same nonzero angular momentum vector and the same size measurements
through degree 23. They exhaust the solutions at those totals. At the
next coefficient each explanation becomes unique. -/
structure Witness (side : Bool) (M N : Masses) (Q V Q' V' : Triple3)
    (f f' : ℝ → Triple3) (t : ℝ) : Prop where
  one : Realization M Q V f t
  two : Realization N Q' V' f' t
  negative : M.energyOf Q V < 0
  same_energy : M.energyOf Q V=N.energyOf Q' V'
  spin : total M Q V≠0
  same_spin : total M Q V=total N Q' V'
  observations : Difference side (inertiaAt M f) (inertiaAt N f') t
  count : SplitAt one.trial two.trial 23

theorem Root.witness (r₀ : Root side x)
    (j : Launch (datumA x) M R₀ ℓ t Q V D f)
    (l : Launch (datumB x) N S₀ ℓ₀ t Q' V' D' f') :
    Witness side M N Q V Q' V' f f' t := by
  have hd := j.global r₀.fastA
  have hd' := l.global r₀.fastB
  subst D D'
  refine ⟨realization j rfl rfl,realization l rfl rfl,?_,Root.energy j l,?_,
    Root.momentum j l,r₀.difference j l,r₀.count j l⟩
  · rw [j.run.total]
    exact r₀.energy_neg
  rw [j.vector]
  exact j.allowed.angular_ne r₀.fastA

theorem Root.provide (r₀ : Root side x) {G : ℝ} (hG : 0<G) :
    ∃ M N : Masses, M.G=G ∧ N.G=G ∧ Ranges side M N ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ Q V Q' V' f f', Witness side M N Q V Q' V' f f' t := by
  obtain ⟨M,_,_,hM,u₀,h₁⟩ := r₀.possibleA.provide hG
  obtain ⟨N,_,_,hN,v₀,h₂⟩ := r₀.possibleB.provide hG
  refine ⟨M,N,hM,hN,r₀.mass_ranges u₀ v₀,?_⟩
  filter_upwards [h₁,h₂] with t ht ht'
  obtain ⟨_,_,_,_,j⟩ := ht
  obtain ⟨_,_,_,_,l⟩ := ht'
  exact ⟨_,_,_,_,_,_,r₀.witness j l⟩

end ProofBox

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
