module

public import ThreeBody.SpaceFlyoutCoulombImpactFifteen

/-! # Order sixteen data in physical variables -/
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

/-- Two synchronized contacts that agree through degree fifteen. -/
structure DuoPlus (M N : Masses) (e : ℝ) (D : Set ℝ) (f : ℝ → Triple3) (d : E)
    (D' : Set ℝ) (f' : ℝ → Triple3) (w : E) (τ α : ℝ) : Prop
    extends Duo M N e D f d D' f' w τ α where
  through : Jet 15 (inertiaAt M f) τ (inertiaAt N f') τ

def shapePower (M : Masses) (x y d : E) :=
  binding M^2*A2 M/‖x‖^5 * (3*⟪y,d⟫^2-‖y‖^2-
    Detection.gravity M/‖x‖^3*(3*⟪x,d⟫^2-‖x‖^2))

def bendPower (M : Masses) (x d : E) :=
  binding M^2*A2 M/‖x‖^5 * (3*⟪x,d⟫*glint M x d)

def quintic (M : Masses) (x d : E) :=
  binding M^5*(A5 M * (L5 ⟪x,d⟫ (‖x‖^2) / ‖x‖^11))

def degree16 (M : Masses) (x y d : E) :=
  511/10*shapePower M x y d + 101/2*bendPower M x d + 98*quintic M x d/signature M

namespace DuoPlus
variable (l : DuoPlus M N e D f d D' f' w τ α)
include l

lemma quartic_eq : quartic M (jacobi M f τ) d = quartic N (jacobi N f' τ) w :=
  l.fourteen.mp (l.through.mono (by decide))

lemma skew_eq : skewChange M f τ d=skewChange N f' τ w :=
  (l.fifteen (l.through.mono (by decide))).mp l.through

lemma strong_power : Diff τ 6 (applied M f) (applied N f') 0 := by
  have h := l.power
  rw [l.skew_eq,sub_self,mul_zero] at h
  exact h

lemma strong_potential : Diff τ 9 (fieldPart M f) (fieldPart N f') 0 ∧
    Diff τ 9 (tidePart M f) (tidePart N f') 0 := by
  have hh := l.potential le_rfl l.cubic (l.after_quartic l.quartic_eq)
  simpa only [l.skew_eq,sub_self,mul_zero,add_zero] using hh

lemma strong_force : Diff τ 9 (sensor (inertiaAt M f)) (sensor (inertiaAt N f')) 0 :=
  Jet.diff_sensor (n:=9) l.through l.one l.two

lemma strong_size : Diff τ 15 (inertiaAt M f) (inertiaAt N f') 0 :=
  ((jet_flat l.one.analytic l.two.analytic).mp l.through).little
    (l.one.analytic.sub l.two.analytic)

lemma strong_rate : Diff τ 12 (dilationAt M f) (dilationAt N f') 0 :=
  Jet.impulse_small (n:=11) l.one l.two l.through

end DuoPlus

end Impact

end Tidal.LongRange

end ThreeBody.Space
