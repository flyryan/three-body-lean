module

public import ThreeBody.SpaceFlyoutCoulombImpactJerk

/-! # Acceleration of the external binding term in the contact clock -/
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
lemma quadratic_correction (hp : ContinuousAt p τ)
    (hq : ∀ᶠ t in 𝓝[≠] τ, HasDerivAt p (q t) t)
    (hd : HasDerivAt q a τ) :
    Tendsto (fun t => (p t-p τ-q τ*(t-τ))/(t-τ)^2) (𝓝[≠] τ) (𝓝 (a/2)) := by
  have hx : ∀ᶠ t in 𝓝[≠] τ, HasDerivAt
      (fun u => p u-p τ-q τ*(u-τ)) (q t-q τ) t := by
    filter_upwards [hq] with t ht
    simpa only [mul_one] using! (ht.sub_const (p τ)).sub
      (((hasDerivAt_id' t).sub_const τ).const_mul (q τ))
  have hy : ∀ᶠ t in 𝓝[≠] τ, HasDerivAt (fun u => (u-τ)^2) (2*(t-τ)) t :=
    Eventually.of_forall fun t => by simpa using! ((hasDerivAt_id' t).sub_const τ).pow 2
  refine HasDerivAt.lhopital_zero_nhdsNE hx hy ?_ ?_ (by simpa using (nearby τ).pow 2) ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_ne_zero two_ne_zero (sub_ne_zero.mpr ht)
  · simpa using ((hp.tendsto.sub_const (p τ)).mono_left
      (nhdsWithin_le_nhds (s:={τ}ᶜ))).sub ((nearby τ).const_mul (q τ))
  apply (hd.tendsto_slope.div_const 2).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have he := sub_ne_zero.mpr (show t≠τ from ht)
  rw [slope_def_field]
  field_simp

theorem Sight.outer_cubic (j : Sight M e D f τ d) :
    Tendsto (fun t => (‖deriv (jacobi M f) t‖^2/2-‖deriv (jacobi M f) τ‖^2/2 -
      ⟪deriv (jacobi M f) τ,Ejection.force M f τ⟫*(t-τ))/lengthAt f t^3)
      (𝓝[≠] τ) (𝓝 (workRate M (jacobi M f τ) (deriv (jacobi M f) τ)/(9*gm M))) := by
  have hc : ContinuousAt (fun t => ‖deriv (jacobi M f) t‖^2/2) τ :=
    ((Ejection.spectator_law j.flight j.here j.separate).continuousAt.norm.pow 2).div_const 2
  have hr : ∀ᶠ t in 𝓝[≠] τ, HasDerivAt (fun u => ‖deriv (jacobi M f) u‖^2/2)
      ⟪deriv (jacobi M f) t,Ejection.force M f t⟫ t := by
    filter_upwards [j.vicinity] with t ht
    obtain ⟨ha,_,hb⟩ := (ordinary_edges _).mp ht.2.2.1
    have he : 0 < separation (f t) := lt_min (norm_pos_iff.mpr ha)
      (norm_pos_iff.mpr (by rw [←neg_sub];exact neg_ne_zero.mpr hb))
    convert! (Ejection.spectator_law j.flight ht.1 he).norm_sq.div_const 2 using 1
    ring
  have hh := (quadratic_correction hc hr j.outer_power).mul j.arc.first_clock
  rw [div_mul_div_cancel₀ two_ne_zero] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact div_mul_div_cancel₀ (pow_ne_zero _ (sub_ne_zero.mpr (show t≠τ from ht)))

end Impact

end Tidal.LongRange

end ThreeBody.Space
