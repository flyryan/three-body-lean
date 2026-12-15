module

public import ThreeBody.SpaceFlyoutCoulombMovement

/-! # Lifting a short shift to the joint limit set -/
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
namespace Site
variable (hf : Site p q x₁ x₂) (j : Pulse b₁ k₁ p) (other : Pulse b₂ k₂ q)
  (still : Calm (fun t => p t-q t))
include hf j other still

theorem move (hr : ¬Rest b₁ k₁ x₁) (hε : 0 < ε) :
    ∃ d : ℝ, d ≠ 0 ∧ |d| < ε ∧ Site p q (x₁+d) (x₂+d) := by
  obtain ⟨w,hw,h₁,h₂⟩ := hf
  obtain ⟨a,ha,δ,hδ,hs⟩ := moving j hw h₁ hr
  obtain ⟨l,hl,hh⟩ := window j h₁ hw (_root_.half_pos hε)
  by_contra hn
  have shifted (h : ℝ) (h₀ : 0 ≤ h) (h₁' : h ≤ l) :
      Tendsto (fun n => p (w n+h)) atTop (𝓝 x₁) := by
    have hu := tendsto_atTop_add_const_right atTop h hw
    apply tends_on_seq j.bounded other.bounded hu
    intro x y hxy φ hφ hx hy
    have hc := (still h h₀).comp (hw.comp hφ.tendsto_atTop)
    have ht := (hx.sub hy).sub ((h₁.sub h₂).comp hφ.tendsto_atTop)
    have he : x-y-(x₁-x₂) = 0 := tendsto_nhds_unique ht hc
    have hd : |x-x₁| ≤ ε/2 := by
      apply le_of_tendsto ((hx.sub_const x₁).abs)
      filter_upwards [hφ.tendsto_atTop.eventually hh] with n hh'
      exact (hh' _ ⟨le_add_of_nonneg_right h₀,add_le_add_right h₁' _⟩).le
    by_contra hz
    apply hn
    refine ⟨x-x₁,sub_ne_zero.mpr hz,hd.trans_lt (half_lt_self hε),?_⟩
    rwa [add_sub_cancel,show x₂+(x-x₁) = y by linarith only [he]]
  let h := min δ (l/2)
  have hp : 0 < h := lt_min hδ (_root_.half_pos hl)
  have hu : h ≤ l/2 := min_le_right _ _
  have hm := (((shifted (2*h) (by positivity) (by linarith)).add h₁).sub
    ((shifted h hp.le (by linarith)).const_mul 2)).abs
  have hx := ge_of_tendsto hm (hs h ⟨hp,min_le_left _ _⟩)
  rw [show x₁+x₁-2*x₁=0 by ring,abs_zero] at hx
  exact (mul_pos ha (sq_pos_of_pos hp)).not_ge hx

lemma zero_recurrence (hx : x₁ = 0) :
    ∀ ε > 0, ∃ y, 0 < y ∧ y < ε ∧ Site p q y y := by
  have hy : x₂ = 0 := by
    rcases balance hf j other still with hb|hb
    · exact hb.2
    exact (hb.1.ne hx.symm).elim
  have hr : ¬Rest b₁ k₁ x₁ := by
    rw [Rest,hx,Real.sqrt_zero,mul_zero]
    exact j.pos.ne'
  intro ε hε
  obtain ⟨d,hd,hb,hh⟩ := move hf j other still hr hε
  rw [hx,hy,zero_add] at hh
  exact ⟨d,lt_of_le_of_ne (hh.positive j) hd.symm,(le_abs_self _).trans_lt hb,hh⟩

end Site

end Echo

end Tidal.LongRange

end ThreeBody.Space
