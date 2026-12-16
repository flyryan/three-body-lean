module

public import ThreeBody.SpaceFlyoutCoulombImpactBlindExample

/-! # Physical escape test from three scalar quantities at a contact -/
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
open Shooting.Inclined (total angular_vector vector_eq)
open Drifting (outerSpin)
open Ejection.Cycle (labels masses)
open Inertia (Listed marker)
variable {N₁ N₂ : Masses} {h₀ a₁ a₂ δ₁ δ₂ : ℝ}
variable {θ₀ σ₀ σ₁ θ₁ γ₁ h₁ : ℝ}

open Ejection (radialSpeed weight)
variable {z₁ z₂ : ℝ}


/-- Sufficient outward motion encoded by inertia and its first derivative. -/
structure Surplus (p : ℝ → ℝ) (τ e L : ℝ) : Prop where
  out : 0 < deriv p τ/2
  fast : L < ((deriv p τ/2)^2/p τ)*√(p τ)
  free : L < ((deriv p τ/2)^2/p τ-2*e)*√(p τ)

def demand (M : Masses) :=
  max (4*Detection.gravity M*outerMass M*√(outerMass M)) (4*Ejection.weight M*√(outerMass M))

lemma Site.dilation (j : Site M e D f τ) :
    dilationAt M f τ=outerMass M * radialSpeed M f τ * rho M f τ := by
  have hp := j.radius_pos
  rw [j.expansion,radialSpeed,Early.outward]
  change _ = _* _ * ‖jacobi M f τ‖
  field_simp

lemma Site.normal (j : Site M e D f τ) :
    (deriv (inertiaAt M f) τ/2)^2/inertiaAt M f τ=outerMass M*radialSpeed M f τ^2 := by
  have h : 0 < rho M f τ := j.radius_pos
  have ho := outer_pos M
  rw [←dilationAt,j.dilation,j.inertia]
  change _ / (outerMass M * rho M f τ^2) = _
  field_simp

lemma Site.root (j : Site M e D f τ) :
    √(inertiaAt M f τ)=√(outerMass M)*rho M f τ := by
  rw [j.inertia,Real.sqrt_mul (outer_pos M).le,Real.sqrt_sq (norm_nonneg _)]
  rfl

theorem Site.depart (j : Site M e D f τ) (h : Surplus (inertiaAt M f) τ e (demand M)) :
    BoundedPair.Signal M e f τ := by
  have hp : 0 < rho M f τ := j.radius_pos
  have ho := outer_pos M
  have hh := mul_pos ho (Real.sqrt_pos.mpr ho)
  obtain ⟨ho',hs,hf⟩ := h
  rw [←dilationAt,j.dilation] at ho'
  rw [demand,j.normal,j.root] at hs hf
  refine ⟨?_,pos_of_mul_pos_right (pos_of_mul_pos_left ho' hp.le) ho.le,?_,?_⟩
  · change 2*lengthAt f τ < rho M f τ
    rwa [j.zero,mul_zero]
  · apply lt_of_mul_lt_mul_right _ hh.le
    linarith only [(max_lt_iff.mp hs).1]
  apply lt_of_mul_lt_mul_right _ (Real.sqrt_nonneg (outerMass M))
  linarith only [(max_lt_iff.mp hf).2]

lemma radial_asymptote (j : Channel M e D f) (hw : 0 < ‖j.W‖) :
    Tendsto (radialSpeed M f) atTop (𝓝 ‖j.W‖) := by
  have h := (j.outer.inner (𝕜:=ℝ) j.velocity).div j.outer.norm hw.ne'
  rw [real_inner_self_eq_norm_sq,sq, mul_div_cancel_right₀ _ hw.ne'] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  simp only [Pi.div_apply,real_inner_smul_left,norm_smul_of_nonneg (inv_pos.mpr ht).le,
    mul_div_mul_left _ _ (inv_ne_zero ht.ne')]
  rfl

end Impact

end Tidal.LongRange

end ThreeBody.Space
