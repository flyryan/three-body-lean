module

public import ThreeBody.SpaceFlyoutCoulombImpactDuoQuartic

/-! # The normalized work terms to cubic order in the separation -/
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
def quadraticPower (M : Masses) (x y d : E) :=
  A2 M*(V2 ⟪x,d⟫ (‖x‖^2) ⟪y,d⟫ ⟪x,y⟫/‖x‖^7)

lemma Sight.even_force (j : Sight M e D f τ d) :
    Tendsto (P2 M f) (𝓝[≠] τ)
      (𝓝 (quadraticPower M (jacobi M f τ) (deriv (jacobi M f) τ) d)) ∧
    ∃ b, Tendsto (fun t => (P2 M f t -
      quadraticPower M (jacobi M f τ) (deriv (jacobi M f) τ) d)/(t-τ)) (𝓝[≠] τ) (𝓝 b) := by
  let g (t : ℝ) := quadraticPower M (jacobi M f t) (deriv (jacobi M f) t) (direction f τ d t)
  have hg : DifferentiableAt ℝ g τ := by
    have h₁ := Ejection.spectator_diff j.law j.separate
    have h₂ := (Ejection.spectator_law j.flight j.here j.separate).differentiableAt
    have h₃ := j.direction_rate.differentiableAt
    have hn : jacobi M f τ ≠ 0 := norm_pos_iff.mp j.radius_pos
    have hr : ‖jacobi M f τ‖^7≠0 := (pow_pos j.radius_pos _).ne'
    have hn' := h₁.norm ℝ hn
    have h₄ := (h₁.hasDerivAt.inner ℝ h₃.hasDerivAt).differentiableAt
    have h₅ := (h₂.hasDerivAt.inner ℝ h₃.hasDerivAt).differentiableAt
    have h₆ := (h₁.hasDerivAt.inner ℝ h₂.hasDerivAt).differentiableAt
    dsimp only [g,quadraticPower,V2,L2]
    fun_prop (disch:=assumption)
  have ha : g =ᶠ[𝓝[≠] τ] P2 M f := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    dsimp only [g]
    rw [direction,ite_eq_right (show t≠τ from ht)]
    rfl
  have hz : g τ=quadraticPower M (jacobi M f τ) (deriv (jacobi M f) τ) d := by
    simp only [g,direction_here]
  rw [←hz]
  refine ⟨(hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ha,
    _,hg.hasDerivAt.tendsto_slope.congr' ?_⟩
  filter_upwards [ha] with t ht
  rw [slope_def_field,ht]


lemma Sight.weighted_quad (j : Sight M e D f τ d) :
    binding M^2 * quadraticPower M (jacobi M f τ) (deriv (jacobi M f) τ) d =
      coreWeight M/2*tideRate M (jacobi M f τ) (deriv (jacobi M f) τ) d := by
  have hr := j.radius_pos
  rw [quadraticPower,A2,V2,L2,coreWeight,tideRate]
  field_simp
  ring

lemma Sight.weighted_cubic (j : Sight M e D f τ d) :
    binding M^3 * cubicPower M (jacobi M f τ) (deriv (jacobi M f) τ) d =
      skewChange M f τ d - 7 * (coreWeight M * (binding M * octupole M (jacobi M f τ) d))*
        (swell M f τ/reach M f τ^2) := by
  have hr : 0<reach M f τ := j.radius_pos
  rw [←static_cubic _ _ _ _ j.radius_pos,cubic_identity,pedestal,skewChange]
  field_simp

namespace Duo
variable (l : Duo M N e D f d D' f' w τ α)
include l

lemma second_force : Diff τ 6 (fun t => lengthAt f t^2*P2 M f t)
    (fun t => lengthAt f' t^2*P2 N f' t) 0 := by
  obtain ⟨_,hj⟩ := l.j.even_force.2
  obtain ⟨_,hk⟩ := l.k.even_force.2
  have hl := (hj.const_mul (binding M^2)).sub (hk.const_mul (binding N^2))
  have hh : binding M^2*quadraticPower M (jacobi M f τ) (deriv (jacobi M f) τ) d =
      binding N^2*quadraticPower N (jacobi N f' τ) (deriv (jacobi N f') τ) w := by
    rw [l.j.weighted_quad,l.k.weighted_quad,l.core,l.nine.rate l.j l.k]
  have he : ∃ a, Diff τ 3 (fun t => binding M^2*P2 M f t)
      (fun t => binding N^2*P2 N f' t) a := by
    refine ⟨_,toDiff1 (hl.congr' ?_)⟩
    filter_upwards with t
    rw [←mul_div_assoc,←mul_div_assoc,mul_sub,mul_sub,hh,←sub_div,sub_sub_sub_cancel_right]
  obtain ⟨_,h⟩ := he
  have ht := l.restore (m:=1) (p:=P2 M f) (q:=P2 N f') (h.lower (by decide : 2<3))
    l.k.limit_P2 (by decide)
  rw [mul_zero] at ht
  exact ht

lemma third_force : Diff τ 6 (fun t => lengthAt f t^3*P3 M f t)
    (fun t => lengthAt f' t^3*P3 N f' t) (α^3*(skewChange M f τ d-skewChange N f' τ w)) := by
  have hh := toDiff0 (l.j.odd_force.1.const_mul (binding M^3))
    (l.k.odd_force.1.const_mul (binding N^3))
  rw [l.j.weighted_cubic,l.k.weighted_cubic,l.core,l.octupoles,l.ratio,
    sub_sub_sub_cancel_right] at hh
  exact l.restore (m:=2) (p:=P3 M f) (q:=P3 N f') hh ⟨_,l.k.odd_force.1⟩ (by decide)

end Duo

end Impact

end Tidal.LongRange

end ThreeBody.Space
