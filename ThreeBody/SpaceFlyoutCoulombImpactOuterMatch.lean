module

public import ThreeBody.SpaceFlyoutCoulombImpactCoreLimit

/-! # The spectator radius and radial velocity agree beyond tidal order -/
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

lemma Site.reach_limit (j : Site M e D f τ) :
    Tendsto (reach M f) (𝓝[≠] τ) (𝓝 (reach M f τ)) :=
  (Ejection.spectator_diff j.law j.separate).continuousAt.norm.tendsto.mono_left nhdsWithin_le_nhds

lemma Site.swell_limit (j : Site M e D f τ) :
    Tendsto (swell M f) (𝓝[≠] τ) (𝓝 (swell M f τ)) :=
  ((Ejection.spectator_diff j.law j.separate).continuousAt.tendsto.inner (𝕜:=ℝ)
    (Ejection.spectator_law j.flight j.here j.separate).continuousAt.tendsto).mono_left
    nhdsWithin_le_nhds

lemma Site.dilation_near (j : Site M e D f τ) :
    ∀ᶠ t in 𝓝[≠] τ, dilationAt M f t = innerMass M*pairing f t + outerMass M*swell M f t := by
  filter_upwards [j.vicinity,j.arc.square_rate] with t ht hu
  obtain ⟨ha,_,hb⟩ := (ordinary_edges _).mp ht.2.2.1
  have he : 0 < separation (f t) := lt_min (norm_pos_iff.mpr ha)
    (norm_pos_iff.mpr (by rw [←neg_sub];exact neg_ne_zero.mpr hb))
  have hh := (Echo.inside_first j.flight ht.1 he).unique (hu.const_mul (innerMass M))
  rw [Echo.insideD,Echo.outerD] at hh
  unfold swell
  linarith only [hh]


namespace Twin
variable (l : Twin M e D f d D' f' w τ)
include l

lemma pairing_small : Tendsto (fun t => (pairing f t-pairing f' t)/(lengthAt f t^2*(t-τ)))
    (𝓝[≠] τ) (𝓝 0) := by
  have hv : Tendsto (fun t =>
      (gm M/lengthAt f t+remainder M e f t-(gm M/lengthAt f' t+remainder M e f' t))/
        lengthAt f t^2) (𝓝[≠] τ) (𝓝 0) := by
    have hh := ((l.small_sensor.sub l.field_silent).div_const (innerMass M)).add l.residual_silent
    rw [sub_zero,zero_div,add_zero] at hh
    apply hh.congr'
    filter_upwards [l.j.measured,l.k.measured,l.j.arc.gap,l.k.arc.gap] with t ht hu hv hw
    have hp := inner_pos M
    have hm : binding M=innerMass M*gm M :=
      ((eq_div_iff (gm_pos M).ne').mp (Channel.mass_identity M).symm).symm
    rw [ht,hu,hm,exteriorDatum,exteriorDatum,fieldPart,fieldPart]
    field_simp
    ring
  have hz := l.j.arc.pairing_limit.sub l.k.arc.pairing_limit
  rw [sub_zero] at hz
  have hr := l.j.arc.integrate_weight 2 hz (by
    filter_upwards [l.j.arc.dw,l.k.arc.dw] with t ht hu
    exact ht.sub hu) hv
  rw [zero_div] at hr
  exact hr

lemma swell_small : Tendsto (fun t => (swell M f t-swell M f' t)/(lengthAt f t^2*(t-τ)))
    (𝓝[≠] τ) (𝓝 0) := by
  have hh := (l.velocity.sub (l.pairing_small.const_mul (innerMass M))).div_const (outerMass M)
  rw [mul_zero,sub_zero,zero_div] at hh
  apply hh.congr'
  filter_upwards [l.j.dilation_near,l.k.dilation_near] with t ht hu
  have hp := outer_pos M
  rw [ht,hu]
  field_simp
  ring

end Twin

end Impact

end Tidal.LongRange

end ThreeBody.Space
