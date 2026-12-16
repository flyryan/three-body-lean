module

public import ThreeBody.SpaceFlyoutCoulombImpactDuoRadial

/-! # The varying numerator of the quadratic work term -/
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

def flowNumerator (M : Masses) (f : ℝ → Triple3) (t : ℝ) :=
  3*aim M f t*along M f t-swell M f t

def atImpact (M : Masses) (f : ℝ → Triple3) (τ : ℝ) (d : E) :=
  3*⟪jacobi M f τ,d⟫*⟪deriv (jacobi M f) τ,d⟫-swell M f τ

lemma Sight.flow_limit (j : Sight M e D f τ d) :
    Tendsto (flowNumerator M f) (𝓝[≠] τ) (𝓝 (atImpact M f τ d)) :=
  ((j.aim_limit.const_mul 3).mul j.along_limit).sub j.swell_limit

lemma Site.swell_rate (j : Site M e D f τ) :
    Tendsto (fun t => (swell M f t-swell M f τ)/(t-τ)) (𝓝[≠] τ)
      (𝓝 (‖deriv (jacobi M f) τ‖^2+⟪jacobi M f τ,Ejection.force M f τ⟫)) := by
  have hd := (Ejection.spectator_diff j.law j.separate).hasDerivAt.inner ℝ
    (Ejection.spectator_law j.flight j.here j.separate)
  rw [real_inner_self_eq_norm_sq,add_comm] at hd
  apply hd.tendsto_slope.congr'
  filter_upwards with t
  rw [slope_def_field]
  rfl

lemma Sight.flow_rate (j : Sight M e D f τ d) :
    Tendsto (fun t => (pedestal M f τ 2 5 (A2 M)*flowNumerator M f t-
      pedestal M f τ 2 5 (A2 M)*atImpact M f τ d)/(t-τ)) (𝓝[≠] τ)
      (𝓝 (shapePower M (jacobi M f τ) (deriv (jacobi M f) τ) d)) := by
  rw [←j.shape_data]
  apply (((j.aligned_rate.const_mul 3).sub j.swell_rate).const_mul _).congr'
  filter_upwards with t
  rw [flowNumerator,atImpact]
  ring

namespace DuoPlus
variable (l : DuoPlus M N e D f d D' f' w τ α)
include l

lemma next_quadratic : Diff τ 3
    (fun t => pedestal M f τ 2 5 (A2 M)*flowNumerator M f t)
    (fun t => pedestal N f' τ 2 5 (A2 N)*flowNumerator N f' t)
    (shapePower M (jacobi M f τ) (deriv (jacobi M f) τ) d -
      shapePower N (jacobi N f' τ) (deriv (jacobi N f') τ) w) := by
  apply toDiff1
  apply (l.j.flow_rate.sub l.k.flow_rate).congr'
  filter_upwards with t
  rw [atImpact,atImpact,l.j.static_speed,l.k.static_speed,l.core,l.nine.rate l.j l.k,
    l.tides,l.ratio,←sub_div,sub_sub_sub_cancel_right]

lemma speed_term : Diff τ 7
    (fun t => lengthAt f t^2*P2 M f t) (fun t => lengthAt f' t^2*P2 N f' t)
    (α^2*(shapePower M (jacobi M f τ) (deriv (jacobi M f) τ) d -
      shapePower N (jacobi N f' τ) (deriv (jacobi N f') τ) w)) := by
  have h := l.combine (n:=3) (i:=1) (k:=4) (a:=A2 M) (b:=A2 N)
    l.next_quadratic l.j.flow_limit l.k.flow_limit (by decide)
  have hh := h.minus (l.radial_work.scale 5)
  rw [mul_zero,sub_zero] at hh
  apply hh.eq <;> filter_upwards with t <;>
    rw [reduced_P2,logRadius,flowNumerator] <;> ring

end DuoPlus

end Impact

end Tidal.LongRange

end ThreeBody.Space
