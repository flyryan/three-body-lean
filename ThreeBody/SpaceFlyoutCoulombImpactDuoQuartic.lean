module

public import ThreeBody.SpaceFlyoutCoulombImpactDuoCubic

/-! # The degree-four angular polynomial and the two consecutive orders -/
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
open Flyout (left right)
open Multipole

lemma static_quartic (M : Masses) (f : ℝ → Triple3) (τ : ℝ) (d : E) :
    pedestal M f τ 4 9 (A4 M)*L4 ⟪jacobi M f τ,d⟫ (reach M f τ^2) =
      quartic M (jacobi M f τ) d := by
  rw [pedestal,quartic,reach]
  ring

lemma Site.small_tail (j : Site M e D f τ) (hp : ∃ b, Tendsto p (𝓝[≠] τ) (𝓝 b))
    {m : ℕ} (hn : n < 2*m) :
    Lead n (chart (fun t => lengthAt f t^m*p t) τ) 0 := by
  obtain ⟨_,hb⟩ := hp
  obtain ⟨x,_,he⟩ := positive_cube (show 0<9*gm M/2 by have := gm_pos M; positivity)
  exact (((j.gap_lead he).power m).weight (hb.comp (cube_punctured τ))).lower hn

namespace Duo
variable (l : Duo M N e D f d D' f' w τ α)
include l

lemma quartic_term : Diff τ 8 (fun t => lengthAt f t^4*C4 M f t)
    (fun t => lengthAt f' t^4*C4 N f' t)
    (α^4*(quartic M (jacobi M f τ) d-quartic N (jacobi N f' τ) w)) := by
  obtain ⟨_,_,hj⟩ := Multipole.fourth l.j.line l.j.range2
  obtain ⟨_,_,hk⟩ := Multipole.fourth l.k.line l.k.range2
  have h := hj.scale (pedestal M f τ 4 9 (A4 M))
  have h' := hk.scale (pedestal N f' τ 4 9 (A4 N))
  rw [static_quartic] at h h'
  exact l.combine (n:=0) (i:=3) (k:=8) (a:=A4 M) (b:=A4 N)
    (toDiff0 h.value h'.value) hj.value hk.value (by decide)

lemma after_quartic (he : quartic M (jacobi M f τ) d=quartic N (jacobi N f' τ) w) :
    Diff τ 9 (fun t => lengthAt f t^4*C4 M f t)
      (fun t => lengthAt f' t^4*C4 N f' t) 0 := by
  obtain ⟨_,_,hj⟩ := Multipole.fourth l.j.line l.j.range2
  obtain ⟨_,_,hk⟩ := Multipole.fourth l.k.line l.k.range2
  have h := hj.scale (pedestal M f τ 4 9 (A4 M))
  have h' := hk.scale (pedestal N f' τ 4 9 (A4 N))
  rw [static_quartic,he,←static_quartic] at h
  have hh := l.combine (n:=1) (i:=3) (k:=8) (a:=A4 M) (b:=A4 N)
    ((h.linear h').lower (by decide : 1<3)) hj.value hk.value (by decide)
  rw [mul_zero] at hh
  exact hh

lemma residual {m : ℕ} (hn : n < 2*m)
    (hp : ∃ b, Tendsto p (𝓝[≠] τ) (𝓝 b)) (hq : ∃ b, Tendsto q (𝓝[≠] τ) (𝓝 b)) :
    Diff τ n (fun t => lengthAt f t^m*p t) (fun t => lengthAt f' t^m*q t) 0 := by
  have hh := (l.j.small_tail hp hn).sub (l.k.small_tail hq hn)
  rw [sub_zero] at hh
  exact hh

end Duo

end Impact

end Tidal.LongRange

end ThreeBody.Space
