module

public import ThreeBody.SpaceFlyoutCoulombImpactPotentialRule

/-! # Leading pair angular momentum at a contact -/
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

lemma Arc.integrate_vector (j : Arc κ α τ ρ ν ψ) (hz : Tendsto X (𝓝[≠] τ) (𝓝 0))
    (hd : ∀ᶠ t in 𝓝[≠] τ, HasDerivAt X (Y t) t)
    (ha : Tendsto (fun t => (ρ t^2)⁻¹ • Y t) (𝓝[≠] τ) (𝓝 y)) :
    Tendsto (fun t => (ρ t^2*(t-τ))⁻¹ • X t) (𝓝[≠] τ) (𝓝 ((3/7:ℝ) • y)) := by
  have hk (i : Fin 3) : Tendsto (fun t => (X t) i/(ρ t^2*(t-τ))) (𝓝[≠] τ)
      (𝓝 (3/7*y i)) := by
    let P : E →L[ℝ] ℝ := EuclideanSpace.proj i
    have hm : ∀ᶠ t in 𝓝[≠] τ, HasDerivAt (fun u => (X u) i) ((Y t) i) t := by
      filter_upwards [hd] with t ht
      exact P.hasFDerivAt.comp_hasDerivAt t ht
    have hp : Tendsto (fun t => (Y t) i/ρ t^2) (𝓝[≠] τ) (𝓝 (y i)) := by
      apply ((P.continuous.tendsto y).comp ha).congr'
      filter_upwards with t
      change P (_ • _) = _
      rw [map_smul,smul_eq_mul,div_eq_inv_mul]
      rfl
    have hw : Tendsto (fun t => X t i) (𝓝[≠] τ) (𝓝 0) := by
      simpa only [map_zero] using! (P.continuous.tendsto 0).comp hz
    convert! j.integrate_weight 2 hw hm hp using 2
    push_cast
    ring
  have hv : Tendsto (fun t i => (X t) i/(ρ t^2*(t-τ))) (𝓝[≠] τ) (𝓝 (fun i => 3/7*y i)) :=
    tendsto_pi_nhds.mpr hk
  apply ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).tendsto _ |>.comp hv).congr'
  filter_upwards with t
  ext i
  simp [div_eq_inv_mul]

def angularKick (M : Masses) (x d : E) :=
  moment d ((M.G*M.m₁) • stretch (-x) d)

theorem Sight.impulse (j : Sight M e D f τ d) :
    Tendsto (fun t => (lengthAt f t^2*(t-τ))⁻¹ • BoundedPair.turn f t) (𝓝[≠] τ)
      (𝓝 ((3/7:ℝ) • angularKick M (jacobi M f τ) d)) := by
  have hx := (BoundedPair.turn_rate j.flight j.here j.separate).continuousAt.tendsto
  rw [show BoundedPair.turn f τ=0 by
    change moment (pair (f τ)) _=0
    rw [show pair (f τ)=0 from norm_eq_zero.mp j.zero,moment_zero_left]] at hx
  refine j.arc.integrate_vector (hx.mono_left nhdsWithin_le_nhds)
    (Y := fun t => moment (pair (f t)) (Bounds.field M (f t))) ?_ ?_
  · filter_upwards [j.vicinity] with t ht
    obtain ⟨ha,_,hb⟩ := (ordinary_edges _).mp ht.2.2.1
    exact BoundedPair.turn_rate j.flight ht.1 (lt_min (norm_pos_iff.mpr ha)
      (norm_pos_iff.mpr (by rw [←neg_sub];exact neg_ne_zero.mpr hb)))
  apply (moment_limit j.ray j.differential).congr'
  filter_upwards with t
  rw [Average.area,←sq,inv_pow]

end Impact

end Tidal.LongRange

end ThreeBody.Space
