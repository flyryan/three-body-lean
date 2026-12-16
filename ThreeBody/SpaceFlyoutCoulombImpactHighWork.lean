module

public import ThreeBody.SpaceFlyoutCoulombImpactIncoming

/-! # Energy and radial remainder at the next order -/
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
namespace Sight
variable (j : Sight M e D f τ d)
include j

theorem work :
    Tendsto (fun t => (instant M e f t-instant M e f τ)/lengthAt f t^2)
      (𝓝[≠] τ) (𝓝 (tide M (jacobi M f τ) d/2)) := by
  have he : ∀ᶠ t in 𝓝[≠] τ, HasDerivAt (fun u => instant M e f u-instant M e f τ)
      ⟪pair (deriv f t),Bounds.field M (f t)⟫ t := by
    filter_upwards [j.vicinity] with t ht
    exact (Shooting.Slow.energy_rate j.flight ht.1 ht.2.2.1).sub_const _
  refine HasDerivAt.lhopital_zero_nhdsNE he j.arc.square_rate
    (j.arc.moving.mono fun _ hv => mul_ne_zero two_ne_zero hv) ?_ ?_ ?_
  · simpa using (j.energy.tendsto.sub_const (instant M e f τ)).mono_left
      (nhdsWithin_le_nhds (s:={τ}ᶜ))
  · simpa using j.length_zero.pow 2
  apply ((j.velocity.inner (𝕜 := ℝ) j.differential).div_const 2).congr'
  filter_upwards [j.arc.gap,j.arc.moving] with t ht hv
  rw [real_inner_smul_left,real_inner_smul_right]
  field_simp

lemma quadratic :
    Tendsto (fun t => (remainder M e f t-2*instant M e f τ)/lengthAt f t^2)
      (𝓝[≠] τ) (𝓝 (2*tide M (jacobi M f τ) d)) := by
  have hh := (j.work.const_mul 2).add j.effect
  rw [show ∀ x : ℝ, 2*(x/2)+x=2*x by intro x; ring] at hh
  apply hh.congr'
  filter_upwards with t
  rw [Impact.remainder]
  ring

lemma outer_work :
    Tendsto (fun t => (⟪deriv (jacobi M f) t,Ejection.force M f t⟫ -
      ⟪deriv (jacobi M f) τ,Ejection.force M f τ⟫)/lengthAt f t) (𝓝[≠] τ) (𝓝 0) := by
  have hv := Ejection.spectator_law j.flight j.here j.separate
  have h := ((hv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).inner
    (𝕜 := ℝ) j.acceleration).add ((below_gap j.arc.scales hv).inner
      (𝕜 := ℝ) (tendsto_const_nhds (x := Ejection.force M f τ)))
  rw [inner_zero_right,inner_zero_left,zero_add] at h
  apply h.congr'
  filter_upwards with t
  rw [real_inner_smul_right,real_inner_smul_left,inner_sub_left,inner_sub_right]
  ring

theorem outer_remainder :
    Tendsto (fun t => (‖deriv (jacobi M f) t‖^2/2-‖deriv (jacobi M f) τ‖^2/2 -
      ⟪deriv (jacobi M f) τ,Ejection.force M f τ⟫*(t-τ))/lengthAt f t^2)
      (𝓝[≠] τ) (𝓝 0) := by
  let g := deriv (jacobi M f)
  let w := Ejection.force M f
  have he : ∀ᶠ t in 𝓝[≠] τ, HasDerivAt
      (fun u => ‖g u‖^2/2-‖g τ‖^2/2-⟪g τ,w τ⟫*(u-τ)) (⟪g t,w t⟫-⟪g τ,w τ⟫) t := by
    filter_upwards [j.vicinity] with t ht
    have hv : HasDerivAt g (w t) t :=
      Ejection.spectator_law j.flight ht.1 (by
        obtain ⟨ha,_,hc⟩ := (ordinary_edges _).mp ht.2.2.1
        exact lt_min (norm_pos_iff.mpr ha) (norm_pos_iff.mpr (by rw [←neg_sub]; exact neg_ne_zero.mpr hc)))
    convert! ((hv.norm_sq.div_const 2).sub_const (‖g τ‖^2/2)).sub
      (((hasDerivAt_id' t).sub_const τ).const_mul ⟪g τ,w τ⟫) using 1
    ring
  refine HasDerivAt.lhopital_zero_nhdsNE he j.arc.square_rate
    (j.arc.moving.mono fun _ hv => mul_ne_zero two_ne_zero hv) ?_ ?_ ?_
  · have hv : ContinuousAt g τ := (Ejection.spectator_law j.flight j.here j.separate).continuousAt
    let p (t : ℝ) := ‖g t‖^2/2-‖g τ‖^2/2-⟪g τ,w τ⟫*(t-τ)
    have hc : ContinuousAt p τ := (show ContinuousAt (fun t =>
      ‖g t‖^2/2 - ‖g τ‖^2/2) τ from (hv.norm.pow 2 |>.div_const _).sub
        continuousAt_const).sub (by fun_prop)
    have hh := hc.tendsto
    rw [show p τ=0 by simp [p]] at hh
    exact hh.mono_left nhdsWithin_le_nhds
  · simpa using j.length_zero.pow 2
  have hl := (j.outer_work.mul j.inverse_pairing).div_const 2
  rw [zero_mul,zero_div] at hl
  apply hl.congr'
  filter_upwards [j.arc.gap,j.arc.moving] with t ht hv
  unfold g w
  field_simp

end Sight

end Impact

end Tidal.LongRange

end ThreeBody.Space
