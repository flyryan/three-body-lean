module

public import ThreeBody.SpaceFlyoutCoulombBends

/-! # A shared slow drift forces the same limiting curvature at every joint cluster point -/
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

lemma oppose (ha : (a-b₁)*√x₁ < k₁) (hb : k₂ < (b-b₂)*√x₂)
    (hab : b < a) : False := by
  obtain ⟨w,hw,still₁,still₂⟩ := hf
  obtain ⟨δ,stillδ,stillδ'⟩ := j.above still₁ hw ha
  obtain ⟨ε,stillε,stillε'⟩ := other.below still₂ hw hb
  let l := min δ ε / 2
  have hl : 0 < l := _root_.half_pos (lt_min stillδ stillε)
  have he : 2*l = min δ ε := by unfold l;ring
  have hi : 0 < a + -b := sub_pos.mpr hab
  obtain ⟨n,hu,hv,hx⟩ := (stillδ'.and (stillε'.and
    (hw.eventually (still.excludes (q:=fun t => deriv p t-deriv q t) hl hi)))).exists
  exact hx ((hu (2*l) ⟨by positivity,he.le.trans (min_le_left _ _)⟩).sub
    (hv (2*l) ⟨by positivity,he.le.trans (min_le_right _ _)⟩))

lemma ordered (hx : 0 < x₂) :
    0 < x₁ ∧ curve b₁ k₁ x₁ ≤ curve b₂ k₂ x₂ := by
  have hl (b : ℝ) (hb : curve b₂ k₂ x₂ < b) : k₂ < (b-b₂)*√x₂ := by
    rw [curve,add_comm,←lt_sub_iff_add_lt,div_lt_iff₀ (Real.sqrt_pos.mpr hx)] at hb
    exact hb
  have hp : 0 < x₁ := by
    by_contra! hn
    have he : (curve b₂ k₂ x₂ + 2 - b₁)*√x₁ < k₁ := by
      rw [Real.sqrt_eq_zero_of_nonpos hn,mul_zero]
      exact j.pos
    exact oppose hf j other still he (hl _ (lt_add_one _)) (by linarith)
  refine ⟨hp,le_of_not_gt fun hh => ?_⟩
  obtain ⟨b,hb,hb'⟩ := exists_between hh
  obtain ⟨a,ha,ha'⟩ := exists_between hb'
  rw [curve,←sub_lt_iff_lt_add',lt_div_iff₀ (Real.sqrt_pos.mpr hp)] at ha'
  exact oppose hf j other still ha' (hl _ hb) ha

theorem balance :
    (x₁ = 0 ∧ x₂ = 0) ∨
    (0 < x₁ ∧ 0 < x₂ ∧ curve b₁ k₁ x₁ = curve b₂ k₂ x₂) := by
  rcases (hf.positive j).eq_or_lt with hx|hx
  · refine Or.inl ⟨hx.symm,?_⟩
    exact le_antisymm (le_of_not_gt fun hy =>
      (ordered hf j other still hy).1.ne hx) (hf.swap.positive other)
  have hq := ordered hf.swap other j still.flip hx
  exact Or.inr ⟨hx,hq.1,le_antisymm (ordered hf j other still hq.1).2 hq.2⟩

end Site

end Echo

end Tidal.LongRange

end ThreeBody.Space
