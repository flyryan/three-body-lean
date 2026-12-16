module

public import ThreeBody.SpaceFlyoutCoulombImpactDrift

/-! # The inner energy magnitude and exterior drift from one collision -/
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
def internal (M : Masses) (e : ℝ) (f : ℝ → Triple3) (τ : ℝ) :=
  innerMass M * instant M e f τ

def rateOf (p : ℝ → ℝ) (τ U : ℝ) :=
  -U*(deriv p τ/2)/p τ

def measuredSquare (h : ℝ) := 6/35*h^2

theorem Site.detail (j : Site M e D f τ) :
    Detail τ (signature M) (finite M e f τ) (measuredSquare (internal M e f τ))
      (rateOf (inertiaAt M f) τ (Impact.exterior M (f τ))) (sensor (inertiaAt M f)) := by
  have he := j.arc.detail (binding_pos M) j.flat j.drift j.measured
  have hp := gm_pos M
  have hb : binding M * (2*instant M e f τ)/(10*gm M) = internal M e f τ/5 := by
    rw [internal,←Channel.mass_identity M]
    field_simp
    ring
  have hc : 30/7*(2*instant M e f τ/(10*gm M))^2*binding M^2 =
      measuredSquare (internal M e f τ) := by
    rw [internal,←Channel.mass_identity M,measuredSquare]
    field_simp
    ring
  rw [hb,hc] at he
  exact he

lemma measuredSquare_inj : measuredSquare a = measuredSquare b ↔ |a|=|b| := by
  rw [measuredSquare,measuredSquare,mul_right_inj' (by norm_num : (6/35:ℝ) ≠ 0),
    ←sq_eq_sq₀ (abs_nonneg a) (abs_nonneg b),sq_abs,sq_abs]

lemma rate_inj (hx : 0 < p τ) (hd : deriv p τ ≠ 0) : rateOf p τ a = rateOf p τ b ↔ a=b := by
  rw [rateOf,rateOf,div_left_inj₀ hx.ne',mul_left_inj' (div_ne_zero hd two_ne_zero),neg_inj]

/-- Exterior binding at a collision if the outer mass combination is known. -/
def exteriorFit (m x : ℝ) := m * √x / x

lemma Site.binding_value (j : Site M e D f τ) :
    Impact.exterior M (f τ)=exteriorFit (√(Inertia.marker M)) (inertiaAt M f τ) := by
  rw [exteriorFit,←j.outside_value,mul_div_cancel_left₀ _ (show 0 < inertiaAt M f τ from j.law.apart).ne']

end Impact

end Tidal.LongRange

end ThreeBody.Space
