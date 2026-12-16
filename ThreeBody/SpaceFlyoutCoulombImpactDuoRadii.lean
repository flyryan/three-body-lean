module

public import ThreeBody.SpaceFlyoutCoulombImpactDuoBase

/-! # How the inverse-distance sensor separates the two scaled radii -/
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

namespace Duo
variable (l : Duo M N e D f d D' f' w τ α)
include l

lemma small {a b : ℝ}
    (h : Diff τ n (fieldPart M f) (fieldPart N f') a)
    (k : Diff τ n (sensor (inertiaAt M f)) (sensor (inertiaAt N f')) b) :
    Diff τ (n+4) (smallAxis M f) (smallAxis N f') ((a-b)*(α*α)) := by
  apply (Lead.prod (h.minus k) (l.fst.prod l.snd)).congr
  filter_upwards [(cube_punctured τ).eventually l.j.measured,
    (cube_punctured τ).eventually l.k.measured,(cube_punctured τ).eventually l.j.arc.gap,
    (cube_punctured τ).eventually l.k.arc.gap] with u hp hq hx hy
  have hb := binding_pos M
  have hc := binding_pos N
  rw [hp,hq,chart,chart,fieldPart,fieldPart,exteriorDatum,exteriorDatum,smallAxis,smallAxis]
  field_simp
  ring

lemma first_small : Diff τ 7 (smallAxis M f) (smallAxis N f') 0 := by
  have hh := l.small l.first_field (l.first_force.lower (by decide : 3<7))
  rw [sub_zero,zero_mul] at hh
  exact hh

lemma first_large : Diff τ 9 (largeAxis M f) (largeAxis N f') 0 := by
  have hh := ((l.first_size.lower (by decide : 9<13)).minus
    ((l.first_small.power l.fst l.snd 1).scale (coreWeight M)))
  rw [mul_zero,sub_zero] at hh
  have hp := Inertia.marker_pos M
  have hz := mul_pos hp (add_pos l.j.large_pos l.k.large_pos)
  have ht := (l.j.large_limit.add l.k.large_limit).const_mul (Inertia.marker M)
  have he := Lead.divided hh (ht.comp (cube_punctured τ)) hz.ne'
  rw [zero_div] at he
  apply he.congr
  filter_upwards [(cube_punctured τ).eventually (ht.eventually_ne hz.ne')] with u hu
  rw [Function.comp_apply,size_scaled M,size_scaled N,←l.core,←l.outer,
    add_sub_cancel_left,add_sub_cancel_left]
  rw [div_eq_iff hu]
  ring

lemma squared {a b : ℝ}
    (h : Diff τ n (fieldPart M f) (fieldPart N f') a)
    (k : Diff τ n (sensor (inertiaAt M f)) (sensor (inertiaAt N f')) b) :
    Diff τ (n+6) (fun t => innerMass M*lengthAt f t^2)
      (fun t => innerMass N*lengthAt f' t^2) (9*(a-b)) := by
  have hc := sig_pos M
  have hh := (Lead.prod (l.small h k) (l.fst.add l.snd)).factor (c:=coreWeight M)
  rw [show coreWeight M*((a-b)*(α*α)*(α+α))=9*(a-b) by
    rw [core_eq,show (a-b)*(α*α)*(α+α)=2*(a-b)*α^3 by ring,l.root]
    field_simp] at hh
  apply hh.congr
  filter_upwards with u
  rw [chart,chart,←core_scaled,←core_scaled,←l.core]
  ring

end Duo

end Impact

end Tidal.LongRange

end ThreeBody.Space
