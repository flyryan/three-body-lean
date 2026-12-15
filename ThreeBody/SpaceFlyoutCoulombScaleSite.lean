module

public import ThreeBody.SpaceFlyoutCoulombScales

/-! # The only ambiguous limit is a stationary pair of positive sizes -/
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

lemma identify_positive (hx : 0 < x₁) (hn : ¬Rest b₁ k₁ x₁) :
    x₁ = x₂ ∧ k₁ = k₂ ∧ b₁ = b₂ := by
  obtain ⟨_,hy,h₀⟩ := (balance hf j other still).resolve_left (fun h => hx.ne' h.1)
  obtain ⟨a,ha,h₁,hs⟩ := move hf j other still hn hx
  have hp : 0 < x₁+a := by linarith only [(abs_lt.mp h₁).1]
  obtain ⟨_,he,h₂⟩ := (balance hs j other still).resolve_left (fun h => hp.ne' h.1)
  obtain ⟨b,hb,h₃,hs'⟩ := move hf j other still hn (abs_pos.mpr ha)
  have hq : 0 < x₁+b := by linarith only [(abs_lt.mp (h₃.trans h₁)).1]
  obtain ⟨_,he',h₄⟩ := (balance hs' j other still).resolve_left (fun h => hq.ne' h.1)
  have hab : a ≠ b := fun h => h₃.ne (congrArg abs h.symm)
  exact recover hx hy other.pos hp he ha hq he' hb hab h₀ h₂ h₄

lemma identify_zero (hx : x₁ = 0) : k₁ = k₂ ∧ b₁ = b₂ := by
  obtain ⟨x,hx',_,hf'⟩ := zero_recurrence hf j other still hx 1 one_pos
  obtain ⟨y,hy,hy',hg'⟩ := zero_recurrence hf j other still hx _ hx'
  have h₀ := ((balance hf' j other still).resolve_left (fun h => hx'.ne' h.1)).2.2
  have h₁ := ((balance hg' j other still).resolve_left (fun h => hy.ne' h.1)).2.2
  have he : 0 < x+(y-x) := by rwa [add_sub_cancel]
  have hr := factor_eq hx' hx' he he (sub_ne_zero.mpr hy'.ne) h₀
    (by rwa [add_sub_cancel])
  have hk := mul_right_cancel₀ (factor_pos hx' he).ne' hr
  rw [hk] at h₀
  exact ⟨hk,add_right_cancel h₀⟩

theorem rest (hm : ¬(k₁ = k₂ ∧ b₁ = b₂)) : Rest b₁ k₁ x₁ := by
  rcases (hf.positive j).eq_or_lt with hx|hx
  · exact (hm (identify_zero hf j other still hx.symm)).elim
  by_contra hr
  exact hm (identify_positive hf j other still hx hr).2

theorem equal (hk : k₁ = k₂) (hb : b₁ = b₂) : x₁ = x₂ := by
  rcases balance hf j other still with hx|⟨hx,hy,hc⟩
  · exact hx.1.trans hx.2.symm
  rw [hk,hb,curve,curve,add_right_inj] at hc
  have hi := (div_eq_div_iff (Real.sqrt_pos.mpr hx).ne'
    (Real.sqrt_pos.mpr hy).ne').mp hc
  have he := mul_left_cancel₀ other.pos.ne' hi
  rw [←Real.sq_sqrt hx.le,←Real.sq_sqrt hy.le,he]

end Site

end Echo

end Tidal.LongRange

end ThreeBody.Space
