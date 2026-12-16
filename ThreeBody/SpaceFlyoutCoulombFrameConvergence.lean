module

public import ThreeBody.SpaceFlyoutCoulombAcross

/-! # Rotating away a frequency with poles at isolated collisions -/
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
open Sundman (kappa kappa_pos)
open Flyout (innerMass outerMass inner_pos outer_pos)
variable {h u v₀ : ℝ} {z : ℝ → Phase}

namespace BinaryEnd
open Detection (rho innerRadius outerRadius positive_gravity)
open Scattering (Tracks Decay limited fixed integrate)
open RadialPhase (instant pairing lenz central)
variable {P₁ Z₁ : Triple3} {k l δ ε η h₀ ω θ₀ : ℝ} {p q p₀ q₀ α β : ℝ → ℝ}
  {R S J₁ F G F₁ G₁ : ℝ → E}
open Scattering (side turn_inverse side_inverse turn_cancel side_cancel)
local notation "roll" => Scattering.turn

structure Bases {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u v : ℝ → H) (angle : ℝ → ℝ) (A B : H) : Prop where
  a : Tracks 1 (fun t => roll (u t) (v t) (-angle t)) (fun _ => A)
  b : Tracks 1 (fun t => side (u t) (v t) (-angle t)) (fun _ => B)

section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {good : ℝ → Prop} {u₁ v₁ u₂ v₂ : ℝ → H} {ang fast err : ℝ → ℝ} {A₀ B₀ : H}

theorem converge [CompleteSpace H] (hp : ∀ T, Sundman.Pieces T good)
    (hu : Decay 0 u₁) (hv : Decay 0 v₁)
    (hc : ∀ᶠ t in atTop, ContinuousAt u₁ t ∧ ContinuousAt v₁ t ∧ ContinuousAt ang t)
    (he : Decay 2 err) (h₁ : Decay 2 u₂) (h₂ : Decay 2 v₂)
    (hz : ∀ᶠ t in atTop, good t → HasDerivAt ang (fast t + err t) t)
    (hr : ∀ᶠ t in atTop, good t →
      HasDerivAt u₁ (fast t • v₁ t + u₂ t) t ∧
      HasDerivAt v₁ ((-fast t) • u₁ t + v₂ t) t) :
    ∃ A B : H, Bases u₁ v₁ ang A B := by
  let u := fun t => -ang t
  obtain ⟨A,ha⟩ := through hp
    (m:=fun t => roll (u₁ t) (v₁ t) (-ang t))
    (m':=fun t => roll (u₂ t) (v₂ t) (-ang t) - err t • side (u₁ t) (v₁ t) (-ang t))
    (by
      filter_upwards [hc] with t ht
      exact ((Real.continuous_cos.continuousAt.comp ht.2.2.neg).smul ht.1).add ((Real.continuous_sin.continuousAt.comp ht.2.2.neg).smul ht.2.1))
    (by
      filter_upwards [hr,hz] with t ht hs h
      exact turn_cancel (ht h).1 (ht h).2 (hs h))
    ((h₁.turn h₂ u).sub (he.smul (hu.side hv u)))
  obtain ⟨B,hb⟩ := through hp
    (m:=fun t => side (u₁ t) (v₁ t) (-ang t))
    (m':=fun t => side (u₂ t) (v₂ t) (-ang t) + err t • roll (u₁ t) (v₁ t) (-ang t))
    (by
      filter_upwards [hc] with t ht
      exact ((Real.continuous_sin.continuousAt.comp ht.2.2.neg).neg.smul ht.1).add ((Real.continuous_cos.continuousAt.comp ht.2.2.neg).smul ht.2.1))
    (by
      filter_upwards [hr,hz] with t ht hs h
      exact side_cancel (ht h).1 (ht h).2 (hs h))
    ((h₁.side h₂ u).add (he.smul (hu.turn hv u)))
  exact ⟨A,B,ha,hb⟩

lemma Bases.first (hs : Bases u₁ v₁ ang A₀ B₀) :
    Tracks 1 u₁ (fun t => roll A₀ B₀ (ang t)) := by
  apply (hs.a.error.turn hs.b.error ang).eq
  filter_upwards with t
  conv_rhs => lhs; rw [← turn_inverse (u₁ t) (v₁ t) (ang t)]
  unfold Scattering.turn side
  module

lemma Bases.second (hs : Bases u₁ v₁ ang A₀ B₀) :
    Tracks 1 v₁ (fun t => side A₀ B₀ (ang t)) := by
  apply (hs.a.error.side hs.b.error ang).eq
  filter_upwards with t
  conv_rhs => lhs; rw [← side_inverse (u₁ t) (v₁ t) (ang t)]
  unfold Scattering.turn side
  module

end

end BinaryEnd

end Tidal.LongRange

end ThreeBody.Space
