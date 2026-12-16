module

public import ThreeBody.SpaceFlyoutCoulombImpactOuterRates

/-! # Quadrupolar power distinguishes squared axial speeds -/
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

lemma reduced_P2 (M : Masses) (f : ℝ → Triple3) (t : ℝ) :
    P2 M f t = A2 M*((3*aim M f t*along M f t-swell M f t)/reach M f t^5)-
      5*C2 M f t*(swell M f t/reach M f t^2) := by
  rw [P2,V2,C2]
  by_cases hr : reach M f t=0
  · simp [hr]
  field_simp

lemma Sight.limit_P2 (j : Sight M e D f τ d) : ∃ z, Tendsto (P2 M f) (𝓝[≠] τ) (𝓝 z) := by
  have ht := j.swell_limit
  have hr := j.reach_limit
  have hh := (((j.aim_limit.const_mul 3).mul j.along_limit).sub ht).div
    (hr.pow 5) (pow_pos j.radius_pos _).ne'
  have hz := (j.limit_C2.const_mul 5).mul (ht.div (hr.pow 2) (pow_pos j.radius_pos _).ne')
  exact ⟨_,((hh.const_mul (A2 M)).sub hz).congr' (Eventually.of_forall fun _ =>
    (reduced_P2 _ _ _).symm)⟩


namespace Twin
variable (l : Twin M e D f d D' f' w τ)
include l

lemma power_quad :
    Tendsto (fun t => (P2 M f t-P2 M f' t)/(t-τ)) (𝓝[≠] τ)
      (𝓝 (2*(directionSpeed M f τ d-directionSpeed M f' τ w))) := by
  have hd : Tendsto (fun t => (3*aim M f t*along M f t-swell M f t-
      (3*aim M f' t*along M f' t-swell M f' t))/(t-τ)) (𝓝[≠] τ)
        (𝓝 (3*(⟪deriv (jacobi M f) τ,d⟫^2-⟪deriv (jacobi M f') τ,w⟫^2))) := by
    have he := (l.product_change.const_mul 3).sub l.swell_slope
    rw [sub_zero] at he
    apply he.congr'
    filter_upwards with t
    ring
  have h₁ := l.divided 5 l.headroom_one hd
    (((l.k.aim_limit.const_mul 3).mul l.k.along_limit).sub l.k.swell_limit)
  have h₂ := l.divided 2 l.headroom_one l.swell_slope l.k.swell_limit
  have h₃ := l.k.swell_limit.div (l.k.reach_limit.pow 2) (pow_pos l.k.radius_pos _).ne'
  have hv := (h₁.const_mul (A2 M)).sub (((h₂.mul l.j.limit_C2).add
    ((l.quad_change.mul (nearby τ)).mul h₃)).const_mul 5)
  simp only [zero_div,mul_zero,zero_mul,add_zero,sub_zero] at hv
  convert! hv.congr' _ using 2
  · rw [directionSpeed,directionSpeed,l.reach_aligned]
    ring
  filter_upwards [self_mem_nhdsWithin] with t ht
  have he := sub_ne_zero.mpr (show t≠τ from ht)
  rw [Pi.div_apply,reduced_P2,reduced_P2,show
    (C2 M f t-C2 M f' t)/(t-τ)^2*(t-τ) = (C2 M f t-C2 M f' t)/(t-τ) by field_simp]
  ring

end Twin

end Impact

end Tidal.LongRange

end ThreeBody.Space
