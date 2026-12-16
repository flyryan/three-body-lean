module

public import ThreeBody.SpaceFlyoutCoulombImpactForces
public import ThreeBody.SpaceFlyoutCoulombImpactRateOdd

/-! # Physical realization of the two scaled force arms -/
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

def roll (M : Masses) (f : ℝ → Triple3) (k t : ℝ) :=
  k/reach M f t^2*lengthAt f t

def rel (M : Masses) (f : ℝ → Triple3) (k t : ℝ) :=
  armLength M f t k/reach M f t

lemma Site.arm_length (j : Site M e D f τ) (k : ℝ) :
    Tendsto (fun t => armLength M f t k) (𝓝[≠] τ) (𝓝 (reach M f τ)) := by
  have hx : Tendsto (fun t => pair (f t)) (𝓝 τ) (𝓝 0) := by
    have hh := (pair_cont.continuousAt.comp j.law.cont).tendsto
    simpa only [Function.comp_apply,show pair (f τ)=0 from norm_eq_zero.mp j.zero] using! hh
  have hh := ((hx.const_smul k).sub
    (Ejection.spectator_diff j.law j.separate).continuousAt.tendsto).norm
  rw [smul_zero,zero_sub,norm_neg] at hh
  exact hh.mono_left nhdsWithin_le_nhds

lemma Site.scaled (j : Site M e D f τ) (k : ℝ) :
    Tendsto (rel M f k) (𝓝[≠] τ) (𝓝 1) ∧ Tendsto (roll M f k) (𝓝[≠] τ) (𝓝 0) := by
  have hp : 0 < reach M f τ := j.radius_pos
  have ha := (j.arm_length k).div j.reach_limit hp.ne'
  rw [div_self hp.ne'] at ha
  have hb := ((tendsto_const_nhds (x:=k)).div (j.reach_limit.pow 2) (pow_pos hp _).ne').mul j.length_zero
  rw [mul_zero] at hb
  exact ⟨ha,hb⟩

lemma Sight.polynomial_limit (j : Sight M e D f τ d) (k : ℝ)
    (g : ℝ → ℝ → ℝ → ℝ) (hg : Continuous (fun q : ℝ × ℝ × ℝ => g q.1 q.2.1 q.2.2)) :
    Tendsto (fun t => g (aim M f t) (reach M f t^2) (roll M f k t))
      (𝓝[≠] τ) (𝓝 (g ⟪jacobi M f τ,d⟫ (reach M f τ^2) 0)) :=
  (hg.tendsto _).comp (j.aim_limit.prodMk_nhds
    ((j.reach_limit.pow 2).prodMk_nhds (j.scaled k).2))

lemma Sight.denominator (j : Sight M e D f τ d) (k : ℝ) :
    Tendsto (fun t => 1+rel M f k t*series (aim M f t) (reach M f t^2) (roll M f k t))
      (𝓝[≠] τ) (𝓝 2) := by
  have hh := j.polynomial_limit k series (by unfold series L2 L3 L4 L5; fun_prop)
  have hv := ((j.scaled k).1.mul hh).const_add 1
  norm_num [series] at hv
  exact hv

theorem Sight.arm (j : Sight M e D f τ d) (k : ℝ) :
    ∀ᶠ t in 𝓝[≠] τ, Arm (reach M f t) (lengthAt f t) (aim M f t) (armLength M f t k) k := by
  filter_upwards [j.reach_limit.eventually (lt_mem_nhds j.radius_pos),j.arc.gap,
    (j.scaled k).1.eventually (lt_mem_nhds one_pos),
    (j.denominator k).eventually (lt_mem_nhds two_pos)] with t ht hu hv hw
  exact ⟨ht,scaled_norm _ k hu ht,ne_of_gt hv,ne_of_gt hw⟩

end Impact

end Tidal.LongRange

end ThreeBody.Space
