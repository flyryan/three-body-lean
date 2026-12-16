module

public import ThreeBody.SpaceFlyoutCoulombImpactDiffSignal

/-! # Normalized comparison of two contacts with possibly different masses -/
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

/-- Comparing through degree thirteen in a common signed cube-root clock.
Gravitational constants and masses may differ. -/
structure Duo (M N : Masses) (e : ℝ) (D : Set ℝ) (f : ℝ → Triple3) (d : E)
    (D' : Set ℝ) (f' : ℝ → Triple3) (w : E) (τ α : ℝ) : Prop where
  j : Sight M e D f τ d
  k : Sight N e D' f' τ w
  one : RecordAt (inertiaAt M f) τ
  two : RecordAt (inertiaAt N f') τ
  early : Jet 13 (inertiaAt M f) τ (inertiaAt N f') τ
  outer : Inertia.marker M=Inertia.marker N
  positive : 0<α
  root : α^3=1/signature M

def quartic (M : Masses) (x d : E) :=
  (binding M)^4 * (A4 M * (L4 ⟪x,d⟫ (‖x‖^2) / ‖x‖^9))

lemma Site.curvature_from_size (j : Site M e D f τ) :
    curvature M (jacobi M f τ) (deriv (jacobi M f) τ) =
      Impact.exterior M (f τ)^2/inertiaAt M f τ + Impact.exterior M (f τ)*
        (3*dilationAt M f τ^2/inertiaAt M f τ^2-2*kineticPart M f τ/inertiaAt M f τ) := by
  have hw := outer_pos M
  have hs := j.radius_pos
  rw [curvature_eq hs,j.inertia,j.expansion,j.exterior_at,kineticPart]
  field_simp

namespace Duo
variable (l : Duo M N e D f d D' f' w τ α)
include l

lemma nine : Nine (inertiaAt M f) τ (inertiaAt N f') τ :=
  l.early.nine l.one l.two l.j.toSite l.k.toSite

lemma sizes : inertiaAt M f τ=inertiaAt N f' τ := l.early.size

lemma dilations : dilationAt M f τ=dilationAt N f' τ := by
  rw [dilationAt,dilationAt,l.nine.eight.seven.rate]

lemma residue : signature M=signature N := by
  obtain ⟨z,hp,hq⟩ := l.nine.eight.seven
  exact (l.j.refined.unique hp.2.2).1.trans (hq.2.2.unique l.k.refined).1

lemma field : Impact.exterior M (f τ)=exterior N (f' τ) := by
  rw [l.j.binding_value,l.k.binding_value,l.outer,l.sizes]

lemma internal_eq : internal M e f τ=internal N e f' τ := by
  have hh := (l.nine.eight.seven.physical l.j l.k).1
  rw [finite,finite,exteriorDatum,exteriorDatum,l.field] at hh
  unfold internal
  linarith only [hh]

lemma kinetic : kineticPart M f τ=kineticPart N f' τ := by
  have hh := l.internal_eq
  rw [internal,internal,Site.inner_energy,Site.inner_energy,l.field] at hh
  simp only [kineticPart,←mul_div_assoc]
  linarith only [hh]

lemma tides : tide M (jacobi M f τ) d=tide N (jacobi N f' τ) w := by
  have hh := (l.nine.eight.seven.physical l.j l.k).2
  rw [tidalCoeff,tidalCoeff,l.residue,l.internal_eq] at hh
  exact mul_left_cancel₀ (mul_pos (by norm_num : (0:ℝ)<6) (sig_pos N)).ne'
    (sub_left_inj.mp hh)

lemma curvature_eq : curvature M (jacobi M f τ) (deriv (jacobi M f) τ)=
    curvature N (jacobi N f' τ) (deriv (jacobi N f') τ) := by
  rw [l.j.curvature_from_size,l.k.curvature_from_size,l.field,l.sizes,l.dilations,l.kinetic]

lemma octupoles : binding M * octupole M (jacobi M f τ) d=
    binding N * octupole N (jacobi N f' τ) w := by
  have he := l.nine.eight.skew l.j l.k
  rw [imprintSkew,imprintSkew,l.residue,l.internal_eq,l.tides,l.curvature_eq,
    skewCoeff,skewCoeff] at he
  exact mul_left_cancel₀ (mul_pos (by norm_num : (0:ℝ)<135/11) (sig_pos N)).ne'
    (add_left_cancel he)

end Duo

end Impact

end Tidal.LongRange

end ThreeBody.Space
