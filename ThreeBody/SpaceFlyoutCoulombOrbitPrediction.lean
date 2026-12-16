module

public import ThreeBody.SpaceFlyoutCoulombOrbitCusp

/-! # A unique periodic displacement for the escaping pair including at zero terminal speed -/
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
def period (M : Masses) (e : ℝ) (W : E) := 2*π/rate M e W

/-- The regular case includes circles, the line case permits binary impacts. -/
def Profile (M : Masses) (e : ℝ) (W : E) (f : ℝ → Triple3) (X : ℝ → E) :=
  (∃ o : Scattering.Ellipse, X = o.position (gm M) (scale M e W) ∧ OrbitFit M e W f o) ∨
  (∃ d θ, ‖d‖ = 1 ∧ X = radialPath M e W d θ ∧ Cusp (rel f) X)

structure Prediction (M : Masses) (e : ℝ) (W : E) (f : ℝ → Triple3) (X : ℝ → E)
    : Prop extends Repeats f X where
  cycle : Function.Periodic X (period M e W)
  model : Profile M e W f X
  error : Cusp (rel f) X

namespace Ray
variable (j : Ray M e D f W)
include j


lemma period_pos : 0 < period M e W := div_pos (mul_pos two_pos pi_pos) j.rate_pos

theorem prediction : ∃ X, Prediction M e W f X := by
  obtain ⟨A,B,k,l,a⟩ := j.aligned
  rcases (disk a.frame).lt_or_eq with h|h
  · let o : Scattering.Ellipse := ⟨A,B,k,l,a.frame,h⟩
    let F := o.position (gm M) (scale M e W)
    have hv : OrbitFit M e W f o := a.elliptic h
    have hp : Function.Periodic F (period M e W) :=
      fun t => (o.periodic (gm_pos M) j.positive t).1
    have hx : Cusp (rel f) F := Cusp.of_tracks hv.1
    exact ⟨F,⟨continuous_iff_continuousAt.mpr fun t =>
      (o.move (gm_pos M) j.positive t).continuousAt,⟨_,j.period_pos,hp⟩,hx.limit⟩,
      hp,Or.inl ⟨o,rfl,hv⟩,hx⟩
  · obtain ⟨d,θ,hd,hx⟩ := a.line h
    have hp : Function.Periodic (radialPath M e W d θ) (period M e W) :=
      fun t => congrArg (fun r : ℝ => r • d)
        (RadialPhase.radial_periodic θ (gm_pos M) j.positive t)
    exact ⟨radialPath M e W d θ,⟨(RadialPhase.radial_cont (gm M) (scale M e W) θ).smul (continuous_const (y:=d)),⟨_,j.period_pos,hp⟩,hx.limit⟩,
      hp,Or.inr ⟨d,θ,hd,rfl,hx⟩,hx⟩

theorem unique : ∃! X, Repeats f X := by
  obtain ⟨X,hx⟩ := j.prediction
  exact ⟨X,hx.toRepeats,fun _ h => h.unique hx.toRepeats⟩

end Ray

/-- No lower bound on pair length and no hypothesis on eccentricity. -/
theorem parabolic_elliptic (H : Flight M e D f) (hd : Ici 0 ⊆ D)
    (hh : Inertia.SlowBinary M f) (he : e < 0) :
    ∃ X, Prediction M e 0 f X ∧ ∀ Y, Repeats f Y ↔ Y = X := by
  obtain ⟨X,hx⟩ := (of_slow H hd hh he).prediction
  exact ⟨X,hx,fun _ => ⟨fun hy => hy.unique hx.toRepeats,fun h => h.symm ▸ hx.toRepeats⟩⟩

end BinaryEnd

end Tidal.LongRange

end ThreeBody.Space
