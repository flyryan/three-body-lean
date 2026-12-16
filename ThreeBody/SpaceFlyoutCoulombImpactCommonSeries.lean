module

public import ThreeBody.SpaceFlyoutCoulombImpactBlendLimit

/-! # Eliminating the perturbed radial scale from the two expansions -/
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

namespace Twin
variable (l : Twin M e D f d D' f' w τ)
include l

lemma field_reduced :
    Tendsto (fun t => (fieldPart M f t-fieldPart M f' t-
        (lengthAt f t^2*(C2 M f t-C2 M f' t)+lengthAt f t^3*(C3 M f t-C3 M f' t)+
          lengthAt f t^4*(C4 M f t-C4 M f' t)+lengthAt f t^5*(C5 M f t-C5 M f' t)))/
        lengthAt f t^5) (𝓝[≠] τ) (𝓝 0) := by
  obtain ⟨_,h₃⟩ := l.k.limit_C3
  obtain ⟨_,h₄⟩ := l.k.limit_C4
  have ha := (l.common_power 0).mul l.k.limit_C2
  have hb := (l.common_power 1).mul h₃
  have hc := (l.common_power 2).mul h₄
  have hd := (l.common_power 3).mul l.k.fifth
  have hh := ((((l.monopole_change.add ha).add hb).add hc).add hd).add
    (l.common_residual 5 l.j.err0 l.k.err0)
  simp only [zero_mul,add_zero] at hh
  apply hh.congr'
  filter_upwards [l.j.aligned_arms,l.k.aligned_arms] with t ht hu
  rw [ht.base,hu.base]
  ring

lemma tide_reduced :
    Tendsto (fun t => (tidePart M f t-tidePart M f' t-
        (2*lengthAt f t^2*(C2 M f t-C2 M f' t)+3*lengthAt f t^3*(C3 M f t-C3 M f' t)+
          4*lengthAt f t^4*(C4 M f t-C4 M f' t)+5*lengthAt f t^5*(C5 M f t-C5 M f' t)))/
        lengthAt f t^5) (𝓝[≠] τ) (𝓝 0) := by
  obtain ⟨_,h₃⟩ := l.k.limit_C3
  obtain ⟨_,h₄⟩ := l.k.limit_C4
  have ha := ((l.common_power 0).mul l.k.limit_C2).const_mul 2
  have hb := ((l.common_power 1).mul h₃).const_mul 3
  have hc := ((l.common_power 2).mul h₄).const_mul 4
  have hd := ((l.common_power 3).mul l.k.fifth).const_mul 5
  have hh := (((ha.add hb).add hc).add hd).add (l.common_residual 5 l.j.err1 l.k.err1)
  simp only [zero_mul,mul_zero,add_zero] at hh
  apply hh.congr'
  filter_upwards [l.j.aligned_arms,l.k.aligned_arms] with t ht hu
  rw [ht.tide,hu.tide]
  ring

lemma applied_reduced :
    Tendsto (fun t => (applied M f t-applied M f' t-
        (lengthAt f t^2*(P2 M f t-P2 M f' t)+lengthAt f t^3*(P3 M f t-P3 M f' t)))/
      (lengthAt f t^2*(t-τ))) (𝓝[≠] τ) (𝓝 0) := by
  obtain ⟨_,h₂⟩ := l.k.limit_P2
  have h₃ := l.k.odd_force.1
  have ha := (l.common_power 0).mul h₂
  have hb := (l.common_power 1).mul h₃
  obtain ⟨_,hp⟩ := l.j.err2
  obtain ⟨_,hq⟩ := l.k.err2
  have hc := (hp.sub ((l.ratio.pow 4).mul hq)).mul l.j.arc.second_small
  have hh := (l.mono_power.add (((ha.add hb).mul l.j.arc.second_small).mul
    l.j.arc.length)).add hc
  simp only [zero_mul,mul_zero,add_zero] at hh
  apply hh.congr'
  filter_upwards [l.j.aligned_arms,l.k.aligned_arms,l.j.arc.gap,self_mem_nhdsWithin] with t ht hu hv hw
  have he := sub_ne_zero.mpr (show t≠τ from hw)
  rw [ht.move,hu.move]
  field_simp
  ring

end Twin

end Impact

end Tidal.LongRange

end ThreeBody.Space
