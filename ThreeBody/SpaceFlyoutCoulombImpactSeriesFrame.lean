module

public import ThreeBody.SpaceFlyoutCoulombImpactEulerChart

/-! # Normalized analytic position pair and clock equations -/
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
/-- Both state vectors have unit norm at the contact. The factor ℓ
is the leading physical separation and R is the spectator radius. -/
structure Frame (M : Masses) (e : ℝ) (D : Set ℝ) (f : ℝ → Triple3) (τ : ℝ)
    (d : E) (ℓ R : ℝ) (X Y : ℝ → E) : Prop extends Sight M e D f τ d where
  leading : ℓ^3=9*gm M/2
  radius : R=‖jacobi M f τ‖
  ax : AnalyticAt ℝ X 0
  ay : AnalyticAt ℝ Y 0
  x₀ : X 0=d
  inner : ∀ u, pair (f (τ+u^3))=(ℓ*u^2) • X u
  outer : ∀ u, jacobi M f (τ+u^3)=R • Y u

lemma lead_pos (hl : ℓ^3=9*gm M/2) : 0 < ℓ := by
  have h : 0 < ℓ^3 := hl.symm ▸ (by have := gm_pos M; positivity : 0 < 9*gm M/2)
  by_contra! he
  exact h.not_ge (by nlinarith only [mul_nonpos_of_nonpos_of_nonneg he (sq_nonneg ℓ)])

theorem normalized (j : Sight M e D f τ d) (hl : ℓ^3=9*gm M/2)
    (H : MaximalFlight M Q V D f) (ho : Sundman.ordinary Q) :
    ∃ X Y, Frame M e D f τ d ℓ ‖jacobi M f τ‖ X Y := by
  obtain ⟨X,hx,h₀,he⟩ := inner_chart j hl H ho
  let R := ‖jacobi M f τ‖
  have hℓ := lead_pos hl
  have hR : 0<R := j.radius_pos
  refine ⟨fun u => ℓ⁻¹ • X u,fun u => R⁻¹ • jacobi M f (τ+u^3),j,hl,rfl,
    (analyticAt_const (v:=ℓ⁻¹)).smul hx,
    (analyticAt_const (v:=R⁻¹)).smul (outer_chart j.toSite H ho),?_,?_,?_⟩
  · rw [h₀,inv_smul_smul₀ hℓ.ne']
  · intro u
    rw [he,mul_comm ℓ,mul_smul,smul_inv_smul₀ hℓ.ne']
  · exact fun _ => (smul_inv_smul₀ hR.ne' _).symm

namespace Frame
variable {R : ℝ} (l : Frame M e D f τ d ℓ R X Y)
include l

lemma positive : 0 < ℓ := lead_pos l.leading

lemma distant : 0 < R := l.radius.symm ▸ l.radius_pos

lemma y₀ : Y 0=R⁻¹ • jacobi M f τ := by
  have h := l.outer 0
  simp only [zero_pow (by decide : 3≠0),add_zero] at h
  rw [h,inv_smul_smul₀ l.distant.ne']

lemma outer_unit : ‖Y 0‖=1 := by
  rw [l.y₀,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr l.distant.le),←l.radius]
  exact inv_mul_cancel₀ l.distant.ne'

lemma normalized_sensor (u : ℝ) :
    chart (inertiaAt M f) τ u =
      outerMass M*R^2*⟪Y u,Y u⟫+innerMass M*ℓ^2*(u^4*⟪X u,X u⟫) := by
  rw [chart,show inertiaAt M f (τ+u^3)=
    innerMass M*‖pair (f (τ+u^3))‖^2+outerMass M*‖jacobi M f (τ+u^3)‖^2 from
    Echo.size_eq M f _,l.inner,l.outer,norm_smul,norm_smul,mul_pow,mul_pow,
    Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]
  ring

end Frame

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
