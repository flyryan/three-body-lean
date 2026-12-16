module

public import ThreeBody.SpaceFlyoutCoulombImpactHighRead

/-! # Linearization of the exterior field on the scale of the colliding pair -/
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
/-- The stretching operator of a unit point mass at offset x. -/
def stretch (x d : E) : E :=
  (3*⟪x,d⟫/‖x‖^5) • x - (‖x‖^3)⁻¹ • d

lemma stretch_inner (hx : 0 < ‖x‖) (hd : ‖d‖=1) :
    ⟪d,stretch x d⟫ = (3*⟪x,d⟫^2/‖x‖^2-1)/‖x‖^3 := by
  rw [stretch,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_comm d x,real_inner_self_eq_norm_sq,hd]
  field_simp

lemma below_gap (j : Scales τ ρ) (hx : HasDerivAt X x τ) :
    Tendsto (fun t => (ρ t)⁻¹ • (X t-X τ)) (𝓝[≠] τ) (𝓝 0) := by
  have hg := j.first.smul hx.tendsto_slope
  rw [zero_smul] at hg
  apply hg.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hn := sub_ne_zero.mpr (show t≠τ from ht)
  change ((t-τ)/ρ t) • ((t-τ)⁻¹ • (X t-X τ)) = _
  rw [smul_smul,show (t-τ)/ρ t*(t-τ)⁻¹=(ρ t)⁻¹ by field_simp]

lemma gradient (hx : 0 < ‖x‖)
    (hz : Tendsto Z (𝓝[≠] τ) (𝓝 x))
    (hd : Tendsto (fun t => (ρ t)⁻¹ • (Z t-x)) (𝓝[≠] τ) (𝓝 (a • d))) :
    Tendsto (fun t => (ρ t)⁻¹ • (pull (Z t)-pull x)) (𝓝[≠] τ) (𝓝 ((-a) • stretch x d)) := by
  have hq : ContinuousAt (fun v : ℝ => Average.secant v ‖x‖) ‖x‖ := by
    unfold Average.secant
    exact ContinuousAt.div (by fun_prop) (by fun_prop)
      (show (‖x‖+‖x‖)*‖x‖^3*‖x‖^3≠0 by positivity)
  have hh := (hq.tendsto.comp hz.norm).mul ((hz.const_add x).inner (𝕜 := ℝ) hd)
  have hl := ((hz.norm.pow 3).inv₀ (pow_ne_zero _ hx.ne')).smul hd
  have he := hl.sub (hh.smul_const x)
  change Tendsto _ _ (𝓝 ((‖x‖^3)⁻¹ • (a • d) -
    (Average.secant ‖x‖ ‖x‖ * ⟪x+x,a • d⟫) • x)) at he
  rw [Average.same hx,real_inner_smul_right,inner_add_left,
    show (‖x‖^3)⁻¹ • (a • d) - (3/(2*‖x‖^5)*(a*(⟪x,d⟫+⟪x,d⟫))) • x =
      (-a) • stretch x d by unfold stretch; module] at he
  apply he.congr'
  filter_upwards [hz.norm.eventually (lt_mem_nhds hx)] with t ht
  change (‖Z t‖^3)⁻¹ • ((ρ t)⁻¹ • (Z t-x)) -
    (Average.secant ‖Z t‖ ‖x‖*⟪x+Z t,(ρ t)⁻¹ • (Z t-x)⟫) • x = _
  rw [real_inner_smul_right,Average.squared,mul_left_comm,←neg_sub (‖x‖^2) (‖Z t‖^2),mul_neg,
    ←Average.difference ht hx,pull,pull]
  module

end Impact

end Tidal.LongRange

end ThreeBody.Space
