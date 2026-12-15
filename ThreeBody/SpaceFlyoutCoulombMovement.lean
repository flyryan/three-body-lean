module

public import ThreeBody.SpaceFlyoutCoulombBalancePoint

/-! # Nonzero limiting curvature forces nearby translated cluster points -/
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
lemma tends_on_seq (hj : Finite p) (hg : Finite q) (hw : Tendsto w₀ atTop atTop)
    (hs : ∀ x y, Site p q x y → ∀ φ : ℕ → ℕ, StrictMono φ →
      Tendsto (fun n => p (w₀ (φ n))) atTop (𝓝 x) →
      Tendsto (fun n => q (w₀ (φ n))) atTop (𝓝 y) → x = a) :
    Tendsto (fun n => p (w₀ n)) atTop (𝓝 a) := by
  by_contra hn
  obtain ⟨U,hU,hne⟩ := not_tendsto_iff_exists_frequently_notMem.mp hn
  obtain ⟨ψ,hψ,hh⟩ := extraction_of_frequently_atTop hne
  have hu := hw.comp hψ.tendsto_atTop
  obtain ⟨x,y,φ,hφ,h₁,h₂⟩ := extract hj hg hu
  have ht := hs x y ⟨_,hu.comp hφ.tendsto_atTop,h₁,h₂⟩
    (ψ ∘ φ) (hψ.comp hφ) h₁ h₂
  rw [←ht] at hU
  obtain ⟨n,hn⟩ := (h₁.eventually hU).exists
  exact hh (φ n) hn

def Rest (b k x : ℝ) := k = -b * √x

lemma moving (hj : Pulse b k p) (hw : Tendsto w₀ atTop atTop)
    (hx : Tendsto (fun n => p (w₀ n)) atTop (𝓝 x₁)) (hr : ¬ Rest b k x₁) :
    ∃ a > 0, ∃ δ > 0, ∀ h ∈ Ioc 0 δ, ∀ᶠ n in atTop,
      a*h^2 ≤ |p (w₀ n+2*h) + p (w₀ n) - 2*p (w₀ n+h)| := by
  rcases lt_or_gt_of_ne hr with hl|hl
  · have hh : ∀ᶠ c in 𝓝[<] (0:ℝ), k < (c-b)*√x₁ := by
      have he : k < (0-b)*√x₁ := by rwa [zero_sub]
      exact (((continuousAt_id.sub continuousAt_const).mul continuousAt_const).eventually
        (lt_mem_nhds he)).filter_mono nhdsWithin_le_nhds
    obtain ⟨c,hc,hc'⟩ := (hh.and eventually_mem_nhdsWithin).exists
    obtain ⟨δ,hδ,hb⟩ := hj.below hx hw hc
    refine ⟨-c,neg_pos.mpr hc',δ/2,_root_.half_pos hδ,?_⟩
    intro h hh
    filter_upwards [hb] with n hn
    apply le_trans _ (neg_le_abs _)
    linarith only [(hn (2*h) ⟨mul_pos two_pos hh.1,by linarith [hh.2]⟩).midpoint hh.1]
  have hh : ∀ᶠ c in 𝓝[>] (0:ℝ), (c-b)*√x₁ < k := by
    have he : (0-b)*√x₁ < k := by rwa [zero_sub]
    exact (((continuousAt_id.sub continuousAt_const).mul continuousAt_const).eventually
      (gt_mem_nhds he)).filter_mono nhdsWithin_le_nhds
  obtain ⟨c,hc,hc'⟩ := (hh.and eventually_mem_nhdsWithin).exists
  obtain ⟨δ,hδ,hb⟩ := hj.above hx hw hc
  refine ⟨c,hc',δ/2,_root_.half_pos hδ,?_⟩
  intro h hh
  filter_upwards [hb] with n hn
  exact ((hn (2*h) ⟨mul_pos two_pos hh.1,by linarith [hh.2]⟩).midpoint hh.1).trans
    (le_abs_self _)

end Echo

end Tidal.LongRange

end ThreeBody.Space
