module

public import ThreeBody.SpaceFlyoutCoulombImpactMultipole

/-! # A differentiable extension of the directed edge, in ordinary time -/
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
lemma vector_slope (h : Tendsto X (𝓝[≠] τ) (𝓝 x))
    (hd : ∀ᶠ t in 𝓝[≠] τ, HasDerivAt X (Y t) t) (hy : Tendsto Y (𝓝[≠] τ) (𝓝 y)) :
    Tendsto (fun t => (t-τ)⁻¹ • (X t-x)) (𝓝[≠] τ) (𝓝 y) := by
  have hk (i : Fin 3) : Tendsto (fun t => ((X t) i-x i)/(t-τ)) (𝓝[≠] τ) (𝓝 (y i)) := by
    let P : E →L[ℝ] ℝ := EuclideanSpace.proj i
    have hm : ∀ᶠ t in 𝓝[≠] τ, HasDerivAt (fun u => (X u) i-x i) ((Y t) i) t := by
      filter_upwards [hd] with t ht
      exact (P.hasFDerivAt.comp_hasDerivAt t ht).sub_const (x i)
    refine HasDerivAt.lhopital_zero_nhdsNE hm (Eventually.of_forall fun t =>
      (hasDerivAt_id' t).sub_const τ) (Eventually.of_forall fun _ => one_ne_zero) ?_ (nearby τ) ?_
    · simpa only [sub_self] using! ((P.continuous.tendsto x).comp h).sub_const (P x)
    simp only [div_one]
    exact (P.continuous.tendsto y).comp hy
  have hv : Tendsto (fun t i => ((X t) i-x i)/(t-τ)) (𝓝[≠] τ) (𝓝 (fun i => y i)) :=
    tendsto_pi_nhds.mpr hk
  apply ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).tendsto _ |>.comp hv).congr'
  filter_upwards with t
  ext i
  simp [div_eq_inv_mul]

def direction (f : ℝ → Triple3) (τ : ℝ) (d : E) (t : ℝ) :=
  if t=τ then d else rayAt f t

lemma direction_here (f : ℝ → Triple3) (τ : ℝ) (d : E) : direction f τ d τ=d := ite_eq_left rfl

lemma Sight.direction_rate (j : Sight M e D f τ d) :
    HasDerivAt (direction f τ d) 0 τ := by
  rw [hasDerivAt_iff_tendsto_slope]
  apply (vector_slope j.ray j.ray_rate j.stationary).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  change _ = (t-τ)⁻¹ • (direction f τ d t-direction f τ d τ)
  rw [direction_here,direction,ite_eq_right (show t≠τ from ht)]
  rfl

end Impact

end Tidal.LongRange

end ThreeBody.Space
