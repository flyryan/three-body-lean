module

public import ThreeBody.SpaceFlyoutCoulombImpactSeriesFrame

/-! # Factoring an analytic vector out of the cubic clock acceleration -/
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
namespace ContactSeries
def rescale (a : ℝ) (n : ℕ) (X : ℝ → E) (u : ℝ) := (a*u^n) • X u

lemma euler_scaled (hx : AnalyticAt ℝ X 0) (a : ℝ) (n : ℕ) :
    euler (rescale a n X) =ᶠ[𝓝 0]
      rescale a n (fun u => euler X u+(n:ℝ) • X u) := by
  filter_upwards [hx.eventually_analyticAt] with u hu
  have h := ((hasDerivAt_pow n u).const_mul a).smul hu.differentiableAt.hasDerivAt
  have he := h.deriv
  change deriv (rescale a n X) u = _ at he
  unfold euler
  rw [he,rescale]
  cases n with
  | zero => simp [smul_comm u a]
  | succ k =>
    simp only [Nat.cast_succ,Nat.add_sub_cancel]
    module

lemma euler_scaled_twice (hx : AnalyticAt ℝ X 0) (a : ℝ) (n : ℕ) :
    euler (euler (rescale a n X)) =ᶠ[𝓝 0] rescale a n
      (fun u => euler (euler X) u+(2*n:ℝ) • euler X u+(n^2:ℝ) • X u) := by
  have h : AnalyticAt ℝ (fun u => euler X u+(n:ℝ) • X u) 0 :=
    (euler_analytic hx).add ((analyticAt_const (v:=(n:ℝ))).smul hx)
  filter_upwards [(euler_scaled hx a n).deriv,euler_scaled h a n,
    hx.eventually_analyticAt,(euler_analytic hx).eventually_analyticAt] with u hu hv h₀ h₁
  have hd := h₁.differentiableAt.hasDerivAt.add
    (h₀.differentiableAt.hasDerivAt.const_smul (n:ℝ))
  change HasDerivAt (fun u => euler X u+(n:ℝ) • X u) _ u at hd
  rw [show euler (euler (rescale a n X)) u=euler
      (rescale a n (fun u => euler X u+(n:ℝ) • X u)) u from congrArg (u • ·) hu,hv]
  simp only [rescale]
  rw [show euler (fun u => euler X u+(n:ℝ) • X u) u =
      u • (deriv (euler X) u + (n:ℝ) • deriv X u) from congrArg (u • ·) hd.deriv]
  rw [show euler (euler X) u=u • deriv (euler X) u from rfl,
    show euler X u=u • deriv X u from rfl]
  module

namespace Frame
variable {R : ℝ} (l : Frame M e D f τ d ℓ R X Y)
include l

lemma close_equation :
    ∀ᶠ u in 𝓝[≠] (0:ℝ), (ℓ*u^2) •
      (euler (euler X) u+euler X u-(2:ℝ) • X u) =
        (9*u^6) • pair (M.accel (f (τ+u^3))) := by
  have h : (fun u => pair (f (τ+u^3)))=rescale ℓ 2 X := funext l.inner
  filter_upwards [pair_rates l.toSite,(euler_scaled l.ax ℓ 2).filter_mono nhdsWithin_le_nhds,
    (euler_scaled_twice l.ax ℓ 2).filter_mono nhdsWithin_le_nhds] with u hu he he'
  have hh := hu.2
  rw [h,he',he,rescale,rescale] at hh
  rw [←sub_eq_iff_eq_add'.mpr hh]
  norm_num
  module

lemma far_equation :
    ∀ᶠ u in 𝓝[≠] (0:ℝ),
      R • euler Y u=(3*u^3) • deriv (jacobi M f) (τ+u^3) ∧
      R • (euler (euler Y) u-(3:ℝ) • euler Y u) =
        (9*u^6) • force M f (τ+u^3) := by
  have h : (fun u => jacobi M f (τ+u^3))=rescale R 0 Y := by
    funext u
    rw [rescale,pow_zero,mul_one,l.outer]
  filter_upwards [jacobi_rates l.toSite,(euler_scaled l.ay R 0).filter_mono nhdsWithin_le_nhds,
    (euler_scaled_twice l.ay R 0).filter_mono nhdsWithin_le_nhds] with u hu he he'
  obtain ⟨hh,hk⟩ := hu
  rw [h,he,rescale] at hh
  rw [h,he',he,rescale,rescale] at hk
  norm_num at hh hk
  exact ⟨hh,by rw [smul_sub,hk,smul_comm R (3:ℝ),add_sub_cancel_left]⟩

end Frame

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
