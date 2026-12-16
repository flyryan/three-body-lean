module

public import ThreeBody.SpaceFlyoutCoulombTidalLoss

/-! # Integrable errors for both vector and scalar axes at any terminal speed -/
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
open Scattering (axisU axisV eccS eccC BoundState driftK driftC driftS driftQ driftD)
def power (M : Masses) (e : ℝ) (f : ℝ → Triple3) (t : ℝ) :=
  -⟪velPair f t,tide M f t⟫ / localScale M e f t

def deltaU (M : Masses) (f : ℝ → Triple3) (t : ℝ) :=
  driftC (gm M) (rel f t) (velPair f t) (tide M f t)
def deltaV (M : Masses) (e : ℝ) (f : ℝ → Triple3) (t : ℝ) :=
  (power M e f t/localScale M e f t) • second M e f t +
  (localScale M e f t*lengthAt f t/gm M) • tide M f t
def deltaS (M : Masses) (e : ℝ) (f : ℝ → Triple3) (t : ℝ) :=
  power M e f t/localScale M e f t * rise M e f t +
  localScale M e f t/gm M * ⟪rel f t,tide M f t⟫
def deltaC (M : Masses) (e : ℝ) (f : ℝ → Triple3) (t : ℝ) :=
  (-2)*localScale M e f t * power M e f t * lengthAt f t / gm M

def angle (M : Masses) (e : ℝ) (f : ℝ → Triple3) (W : E) (t : ℝ) :=
  rate M e W*t + rise M e f t
def fault (M : Masses) (e : ℝ) (f : ℝ → Triple3) (W : E) (t : ℝ) :=
  -(localScale M e f t^3 / gm M - rate M e W) + deltaS M e f t
def rapid (M : Masses) (f : ℝ → Triple3) (t : ℝ) :=
  Scattering.omega (gm M) (rel f t) (velPair f t)

namespace Ray
variable (j : Ray M e D f W)
include j


lemma first_bound : Decay 0 (first M e f) :=
  limited (j.safe.mono fun _ ht => ht.frame.bounds.1)

lemma second_bound : Decay 0 (second M e f) :=
  limited (j.safe.mono fun _ ht => ht.frame.bounds.2.1)

lemma rise_bound : Decay 0 (rise M e f) :=
  limited (b:=1) (j.safe.mono fun _ ht => ht.frame.bounds.2.2.1)

lemma fall_bound : Decay 0 (fall M e f) :=
  limited (b:=1) (j.safe.mono fun _ ht => ht.frame.bounds.2.2.2)

lemma spin_power : Decay 2 (power M e f) :=
  j.kinetic_work.neg.div (div_pos j.positive two_pos) j.away

lemma dV : Decay 2 (deltaV M e f) :=
  ((j.spin_power.div (div_pos j.positive two_pos) j.away).smul j.second_bound).add
    (((j.scale_bound.mul j.distance).div_const (gm M)).smul j.tide_bound)

lemma dS : Decay 2 (deltaS M e f) :=
  ((j.spin_power.div (div_pos j.positive two_pos) j.away).mul j.rise_bound).add
    ((j.scale_bound.div_const (gm M)).mul j.relative_force)

lemma dC : Decay 2 (deltaC M e f) :=
  (((j.scale_bound.const_mul (-2)).mul j.spin_power).mul j.distance).div_const (gm M)

lemma phase_error : Decay 2 (fault M e f W) :=
  j.rate_tracks.error.neg.add j.dS

end Ray

end BinaryEnd

end Tidal.LongRange

end ThreeBody.Space
