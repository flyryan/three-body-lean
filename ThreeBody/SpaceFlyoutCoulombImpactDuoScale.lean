module

public import ThreeBody.SpaceFlyoutCoulombImpactDuo

/-! # The two Jacobi radii in units of their binding strengths -/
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

def smallAxis (M : Masses) (f : ℝ → Triple3) (t : ℝ) := lengthAt f t / binding M
def largeAxis (M : Masses) (f : ℝ → Triple3) (t : ℝ) := reach M f t / A0 M
def coreWeight (M : Masses) := innerMass M*(binding M)^2
def outerFlow (M : Masses) (f : ℝ → Triple3) (t : ℝ) := outerMass M*swell M f t
def innerFlow (M : Masses) (f : ℝ → Triple3) (t : ℝ) := innerMass M*pairing f t

lemma core_eq (M : Masses) : coreWeight M=9*signature M/2 := by
  rw [coreWeight,←Channel.mass_identity M,signature,firstCoeff]
  have hg := gm_pos M
  field_simp

lemma large_eq (M : Masses) : Inertia.marker M=outerMass M*(A0 M)^2 := by
  rw [polarity,Inertia.marker]
  change Detection.gravity M^2*outerMass M^3=_
  ring

lemma A0_pos (M : Masses) : 0<A0 M := by
  rw [polarity]
  exact mul_pos (outer_pos M) (positive_gravity M)

lemma core_scaled (M : Masses) (f : ℝ → Triple3) (t : ℝ) :
    coreWeight M*smallAxis M f t^2 = innerMass M*lengthAt f t^2 := by
  have hp := binding_pos M
  rw [coreWeight,smallAxis]
  field_simp

lemma size_scaled (M : Masses) (f : ℝ → Triple3) (t : ℝ) :
    inertiaAt M f t=coreWeight M*smallAxis M f t^2+Inertia.marker M*largeAxis M f t^2 := by
  have ho := A0_pos M
  have hi : inertiaAt M f t=innerMass M*lengthAt f t^2+outerMass M*reach M f t^2 :=
    Echo.size_eq M f t
  rw [hi,core_scaled,large_eq,largeAxis]
  field_simp

lemma Site.large_limit (j : Site M e D f τ) :
    Tendsto (largeAxis M f) (𝓝[≠] τ) (𝓝 (largeAxis M f τ)) :=
  j.reach_limit.div_const (A0 M)

lemma Site.large_pos (j : Site M e D f τ) : 0<largeAxis M f τ :=
  div_pos j.radius_pos (A0_pos M)

lemma Site.small_lead (j : Site M e D f τ) (ha : α^3=1/signature M) :
    Lead 2 (chart (smallAxis M f) τ) α := by
  have hp := binding_pos M
  have hg := gm_pos M
  have hl := (j.gap_lead (a:=α*binding M) (by
    rw [mul_pow,ha,signature,firstCoeff]
    field_simp)).div_const (binding M)
  rw [mul_div_cancel_right₀ _ hp.ne'] at hl
  apply hl.congr'
  filter_upwards with u
  rw [chart,smallAxis,div_right_comm]

lemma Site.inner_limit (j : Site M e D f τ) :
    Tendsto (innerFlow M f) (𝓝[≠] τ) (𝓝 0) := by
  unfold innerFlow
  simpa only [mul_zero] using j.arc.pairing_limit.const_mul (innerMass M)

namespace Duo
variable (l : Duo M N e D f d D' f' w τ α)
include l

lemma core : coreWeight M=coreWeight N := by rw [core_eq,core_eq,l.residue]

lemma fst : Lead 2 (chart (smallAxis M f) τ) α := l.j.small_lead l.root

lemma snd : Lead 2 (chart (smallAxis N f') τ) α := l.k.small_lead (l.residue ▸ l.root)

lemma initial_large : largeAxis M f τ=largeAxis N f' τ := by
  have hh := l.sizes
  rw [size_scaled,size_scaled,l.outer,show smallAxis M f τ=0 by rw [smallAxis,l.j.zero,zero_div],
    show smallAxis N f' τ=0 by rw [smallAxis,l.k.zero,zero_div]] at hh
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,zero_add] at hh
  exact (sq_eq_sq₀ l.j.large_pos.le l.k.large_pos.le).mp
    (mul_left_cancel₀ (Inertia.marker_pos N).ne' hh)

end Duo

end Impact

end Tidal.LongRange

end ThreeBody.Space
