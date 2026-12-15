module

public import ThreeBody.SpaceFlyoutCoulombSites

/-! # Local curvature comparisons that stay valid at a zero of the squared distance -/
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
open Sundman (kappa kappa_pos)
open Flyout (innerMass outerMass inner_pos outer_pos)
variable {h u v₀ : ℝ} {z : ℝ → Phase}

namespace Echo
variable {z₁ z₂ p q p₀ q₀ p₁ p₂ v₁ v₂ : ℝ → ℝ}
  {k k₁ k₂ b₁ b₂ x₁ x₂ y₁ y₂ σ τ η ε δ h u l β α C₀ : ℝ}
  {w₀ : ℕ → ℝ}
lemma Pulse.window {P : ℝ → Prop} (j : Pulse b k p)
    (hx : Tendsto (fun n => p (w₀ n)) atTop (𝓝 x₁))
    (hw : Tendsto w₀ atTop atTop) (he : ∀ᶠ x in 𝓝 x₁, P x) :
    ∃ δ > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc (w₀ n) (w₀ n+δ), P (p t) := by
  obtain ⟨ε,hε,hh⟩ := Metric.mem_nhds_iff.mp he
  obtain ⟨δ,hδ,h⟩ := Site.window j hx hw hε
  refine ⟨δ,hδ,?_⟩
  filter_upwards [h] with n hn
  intro t ht
  exact hh (Metric.mem_ball.mpr (by rw [Real.dist_eq];exact hn t ht))

lemma Pulse.above (j : Pulse b k p)
    (hx : Tendsto (fun n => p (w₀ n)) atTop (𝓝 x₁)) (hw : Tendsto w₀ atTop atTop)
    (ha : (a-b)*√x₁ < k) :
    ∃ δ > 0, ∀ᶠ n in atTop, ∀ h ∈ Ioc 0 δ,
      Bent p (deriv p) a (w₀ n) (w₀ n+h) := by
  have hh : ∀ᶠ c in 𝓝[>] a, (c-b)*√x₁ < k :=
    (((continuousAt_id.sub continuousAt_const).mul continuousAt_const).eventually
      (gt_mem_nhds ha)).filter_mono nhdsWithin_le_nhds
  obtain ⟨c,hc,hc'⟩ := (hh.and eventually_mem_nhdsWithin).exists
  have hv : ∀ᶠ y in 𝓝 x₁, (c-b)*√y < k :=
    (continuousAt_const.mul Real.continuous_sqrt.continuousAt).eventually (gt_mem_nhds hc)
  obtain ⟨δ,hδ,he⟩ := j.window hx hw hv
  refine ⟨δ,hδ,?_⟩
  filter_upwards [he,hw.eventually (j.lower (show a < c from hc'))] with n hn hi
  intro h hl
  apply hi _ (le_add_of_nonneg_right hl.1.le)
  intro u hu hp
  rw [curve,←sub_le_iff_le_add',le_div_iff₀ (Real.sqrt_pos.mpr hp)]
  exact (hn _ ⟨hu.1,hu.2.trans (add_le_add_right hl.2 _)⟩).le

lemma Pulse.below (j : Pulse b k p)
    (hx : Tendsto (fun n => p (w₀ n)) atTop (𝓝 x₁)) (hw : Tendsto w₀ atTop atTop)
    (ha : k < (a-b)*√x₁) :
    ∃ δ > 0, ∀ᶠ n in atTop, ∀ h ∈ Ioc 0 δ,
      Bent (fun u => -p u) (fun u => -deriv p u) (-a) (w₀ n) (w₀ n+h) := by
  have hh : ∀ᶠ c in 𝓝[<] a, k < (c-b)*√x₁ :=
    (((continuousAt_id.sub continuousAt_const).mul continuousAt_const).eventually
      (lt_mem_nhds ha)).filter_mono nhdsWithin_le_nhds
  obtain ⟨c,hc,hc'⟩ := (hh.and eventually_mem_nhdsWithin).exists
  have hv : ∀ᶠ y in 𝓝 x₁, k < (c-b)*√y :=
    (continuousAt_const.mul Real.continuous_sqrt.continuousAt).eventually (lt_mem_nhds hc)
  obtain ⟨δ,hδ,he⟩ := j.window hx hw hv
  refine ⟨δ,hδ,?_⟩
  filter_upwards [he,hw.eventually (j.upper (show c < a from hc'))] with n hn hi
  intro h hl
  apply hi _ (le_add_of_nonneg_right hl.1.le)
  intro u hu hp
  rw [curve,add_comm,←le_sub_iff_add_le,div_le_iff₀ (Real.sqrt_pos.mpr hp)]
  exact (hn _ ⟨hu.1,hu.2.trans (add_le_add_right hl.2 _)⟩).le

end Echo

end Tidal.LongRange

end ThreeBody.Space
