module

public import ThreeBody.SpaceFlyoutCoulombOrbitLimits

/-! # Recovering the pair displacement without dividing by its length -/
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

def locus (A B : E) (k l φ : ℝ) :=
  (1-side k l φ) • roll A B φ + roll k l φ • side A B φ

namespace Aligned
variable (j : Aligned M e D f W A B k l)
include j


lemma angle_residue : Decay 1 (fun t =>
    angle M e f W t - roll k l (angle M e f W t) - rate M e W*t) := by
  refine j.scalars.first.error.eq ?_
  filter_upwards with t
  unfold angle
  ring

theorem displacement {φ : ℝ → ℝ} (h : Tracks 1 (angle M e f W) φ) :
    Tracks 1 (rel f) (fun t => axis M e W • locus A B k l (φ t)) := by
  have h₁ := j.vectors.first.trans (h.turn A B)
  have h₂ := j.vectors.second.trans (h.side A B)
  have h₃ := j.scalars.first.trans (h.turn k l)
  have h₄ := (Tracks.refl 1 (fun _ => (1:ℝ))).sub (j.scalars.second.trans (h.side k l))
  have hx := (h₄.smul h₁ ((fixed 1).sub j.fall_bound) (h₁.bound_right j.first_bound)).add
    (h₃.smul h₂ j.rise_bound (h₂.bound_right j.second_bound))
  have hs := (j.scale_tracks.ratio (by decide) j.positive (gm M)).weaken (show 1 ≤ 2 by decide)
  have hb := Decay.tendsto_bound (hs.limit (by decide))
  have hu := (fixed A).turn (fixed B) φ
  have hv := (fixed A).side (fixed B) φ
  have hp := (fixed k).turn (fixed l) φ
  have hq := (fixed k).side (fixed l) φ
  have hd := hs.smul hx hb ((((fixed 1).sub hq).smul hu).add (hp.smul hv))
  exact hd.congr (j.safe.mono fun _ ht => ht.recover.symm) (Eventually.of_forall fun _ => rfl)

lemma exact_angle :
    Tracks 1 (rel f) (fun t => axis M e W • locus A B k l (angle M e f W t)) :=
  j.displacement (Tracks.refl 1 _)

end Aligned

end BinaryEnd

end Tidal.LongRange

end ThreeBody.Space
