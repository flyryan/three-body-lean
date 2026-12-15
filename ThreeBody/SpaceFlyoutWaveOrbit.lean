module

public import ThreeBody.SpaceFlyoutWavePlanar

/-! # The planar Newton system on the inner Sundman clock -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release Burrau
open Tidal Tidal.Shooting
open Tidal.Shooting.Tilt (mass base normal axis initial Chosen)
open Tidal.Ejection (jacobi radialSpeed)
open Tidal.BoundedPair (lengthAt)
open Tidal.RadialPhase (instant)
open scoped ComplexConjugate
namespace Tidal.Shooting.Wave
variable {D : Set ℝ} {Q V P : Triple3} {f : ℝ → Triple3} {α : ℝ → ℝ}
  {s t e p k a b h c d : ℝ} {z w m n v : ℂ} {x y : E}
lemma outer_flat (h : planar P) :
    (P.2.1 - P.1) 2 = 0 ∧ (P.2.2 - P.1) 2 = 0 := by
  obtain ⟨h₁,h₂,h₃⟩ := flat_all h
  simp [h₁,h₂,h₃]

lemma xy_perturb (h : planar P) :
    xy (Bounds.field mass P) = fC (xy (pair P)) (xy (Flyout.offset mass P)) := by
  rw [Bounds.field,xy_smul,xy_sub,project_pull (outer_flat h).1,project_pull (outer_flat h).2,
    plus_eq,minus_eq,pull_neg,pull_neg,fC]
  norm_num [Tilt.mass]
  ring

lemma xy_accel (h : planar P) :
    xy (pair (mass.accel P)) =
    fC (xy (pair P)) (xy (Flyout.offset mass P)) - 2*pullC (xy (pair P)) := by
  rw [Bounds.relative,xy_sub,xy_smul,xy_perturb h,Tilt.Kick.central,project_pull (pair_planar h)]
  norm_num

lemma xy_outer (h : planar (f t)) :
    xy (Ejection.force mass f t) = gC (xy (pair (f t))) (xy (jacobi mass f t)) := by
  rw [←Slow.far_eq,Slow.farForce,jacobi,Slow.left_node,Slow.right_node,xy_smul,xy_add,
    project_pull (outer_flat h).1,project_pull (outer_flat h).2,plus_eq,minus_eq,
    pull_neg,pull_neg,gC]
  push_cast
  ring

structure Orbit where
  x : ℝ → ℂ
  u : ℝ → ℂ
  y : ℝ → ℂ
  v : ℝ → ℂ
  h : ℝ → ℝ

namespace Orbit
variable (o : Orbit)

def r (s : ℝ) := ‖o.x s‖
def R (s : ℝ) := ‖o.y s‖
def F (s : ℝ) := fC (o.x s) (o.y s)
def G (s : ℝ) := gC (o.x s) (o.y s)
def j (s : ℝ) := (conj (o.x s)*o.u s).im
def H (s : ℝ) := (conj (o.y s)*o.v s).im
def J (s : ℝ) := (conj (o.y s)*o.v s).re / o.R s

/-- Differential equations and pointwise identities in ds=dt/r. -/
structure Law (s : ℝ) : Prop where
  hr : 0 < o.r s
  hR : 0 < o.R s
  binding : o.h s = ‖o.u s‖^2/2 - 2/o.r s
  rx : HasDerivAt o.x ((o.r s:ℂ)*o.u s) s
  ru : HasDerivAt o.u ((o.r s:ℂ)*(o.F s - 2*pullC (o.x s))) s
  ry : HasDerivAt o.y ((o.r s:ℂ)*o.v s) s
  rv : HasDerivAt o.v ((o.r s:ℂ)*o.G s) s
  rh : HasDerivAt o.h (o.r s * (conj (o.u s)*o.F s).re) s
  rR : HasDerivAt o.R (o.r s * o.J s) s

/-- Domain information used for a uniform estimate of a tail. -/
structure Outgoing (p k : ℝ) : Prop where
  launch_x : o.x 0 = 1
  launch_u : o.u 0 = Complex.I*k
  launch_y : o.y 0 = 300+400*Complex.I
  launch_v : o.v 0 = p*((3+4*Complex.I)/5)
  speed : 1 ≤ p
  tuned : |k| ≤ 1/200000
  law : ∀ s ≥ 0, o.Law s
  negative : ∀ s ≥ 0, |o.h s + 2| ≤ 1/200000
  angular : ∀ s ≥ 0, |o.j s| ≤ 1/200000
  balance : ∀ s ≥ 0, o.H s = 3/4*(k-o.j s)
  escape : ∀ s ≥ 0, 500+24/100*p*s ≤ o.R s
  rate : ∀ s ≥ 0, |o.J s-p| ≤ 61/10000
  final : Tendsto o.j atTop (𝓝 0)

lemma r_nonnegative (s : ℝ) : 0 ≤ o.r s := norm_nonneg _

end Orbit

end Tidal.Shooting.Wave

end ThreeBody.Space
