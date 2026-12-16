module

public import ThreeBody.SpaceFlyoutCoulombImpactSite

/-! # Radial motion immediately on both sides of a binary -/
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
namespace Site
variable (j : Site M e D f τ)
include j

lemma product_bound :
    ∀ᶠ t in 𝓝 τ, (lengthAt f t * ‖pair (deriv f t)‖)^2 ≤
      2*lengthAt f t*(gm M+lengthAt f t*instant M e f t) := by
  filter_upwards [eventually_nhdsWithin_iff.mp j.vicinity] with t ht
  by_cases he : t = τ
  · subst t
    simp [j.zero]
  obtain ⟨_,hz,ho,hp⟩ := ht he
  rw [RadialPhase.instant_eq hz ho,specific]
  change 0 < ‖pair (f t)‖ at hp
  change (‖pair (f t)‖ * _)^2 ≤ 2*‖pair (f t)‖*(gm M+‖pair (f t)‖*_)
  apply le_of_eq
  field_simp
  ring

lemma slow :
    Tendsto (fun s => lengthAt f s*‖pair (deriv f s)‖) (𝓝 τ) (𝓝 0) := by
  have he := ((j.length.tendsto.const_mul 2).mul
    ((j.length.tendsto.mul j.energy.tendsto).const_add (gm M))).sqrt
  rw [j.zero,mul_zero,zero_mul,Real.sqrt_zero] at he
  refine squeeze_zero_norm' ?_ he
  filter_upwards [j.product_bound] with s hs
  apply Real.le_sqrt_of_sq_le
  rw [Real.norm_eq_abs,sq_abs]
  exact hs

lemma pairing_cont : ContinuousAt (pairing f) τ := by
  rw [ContinuousAt,RadialPhase.pairing_zero j.zero]
  refine squeeze_zero_norm' (Eventually.of_forall fun s => ?_) j.slow
  rw [Real.norm_eq_abs]
  exact abs_real_inner_le_norm _ _

lemma steep : ∀ᶠ s in 𝓝[≠] τ, |s-τ| ≤ |pairing f s| := by
  apply RadialPhase.steep_near j.pairing_cont (RadialPhase.pairing_zero j.zero)
  have he : ContinuousAt (fun t => (1-remainder M e f t)*lengthAt f t) τ :=
    (continuousAt_const.sub j.force).mul j.length
  have hk : (1-remainder M e f τ)*lengthAt f τ < gm M := by
    rw [j.zero,mul_zero]
    exact gm_pos M
  filter_upwards [j.vicinity,mem_nhdsWithin_of_mem_nhds (he.eventually (gt_mem_nhds hk))]
    with t ht hu
  refine ⟨_,(regular_rate ht.2.1 ht.2.2.1).2,?_⟩
  linarith only [(lt_div_iff₀ ht.2.2.2).mpr hu]

theorem arc : Arc (gm M) (2*instant M e f τ) τ (lengthAt f) (pairing f) (remainder M e f) := by
  refine ⟨gm_pos M,j.length_zero,?_,?_,j.vicinity.mono fun t ht => ht.2.2.2,?_,
    j.vicinity.mono fun _ ht => (regular_rate ht.2.1 ht.2.2.1).1,
    j.vicinity.mono fun _ ht => (regular_rate ht.2.1 ht.2.2.1).2⟩
  · have hp := j.pairing_cont.tendsto
    rw [RadialPhase.pairing_zero j.zero] at hp
    exact hp.mono_left nhdsWithin_le_nhds
  · have hp := j.force.tendsto
    rw [j.value] at hp
    exact hp.mono_left nhdsWithin_le_nhds
  filter_upwards [j.steep,self_mem_nhdsWithin] with t ht he
  exact abs_pos.mp (lt_of_lt_of_le (abs_pos.mpr (sub_ne_zero.mpr he)) ht)

end Site

end Impact

end Tidal.LongRange

end ThreeBody.Space
