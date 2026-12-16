module

public import ThreeBody.SpaceFlyoutCoulombImpactDuoHarmonics

/-! # Removing the common radial work in the quadrupole expansion -/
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

def logRadius (M : Masses) (f : ℝ → Triple3) (t : ℝ) := swell M f t/reach M f t^2

lemma Site.log_limit (j : Site M e D f τ) :
    Tendsto (logRadius M f) (𝓝[≠] τ) (𝓝 (logRadius M f τ)) :=
  j.swell_limit.div (j.reach_limit.pow 2) (pow_pos j.radius_pos _).ne'

lemma Site.log_value (j : Site M e D f τ) : ∀ᶠ t in 𝓝[≠] τ,
    outerFlow M f t / (Inertia.marker M*largeAxis M f t^2) = logRadius M f t := by
  have ha := A0_pos M
  have hm := outer_pos M
  filter_upwards [j.reach_limit.eventually
    (lt_mem_nhds (show 0<reach M f τ from j.radius_pos))] with t ht
  rw [outerFlow,large_eq,largeAxis,logRadius]
  field_simp

lemma Sight.quad_lead (j : Sight M e D f τ d) :
    ∃ a, Lead 4 (chart (fun t => lengthAt f t^2*C2 M f t) τ) a := by
  obtain ⟨x,_,he⟩ := positive_cube (show 0<9*gm M/2 by have := gm_pos M; positivity)
  exact ⟨_,((j.gap_lead he).power 2).weight (j.limit_C2.comp (cube_punctured τ))⟩

namespace DuoPlus
variable (l : DuoPlus M N e D f d D' f' w τ α)
include l

lemma radial_current : Diff τ 3 (logRadius M f) (logRadius N f') 0 := by
  have hd := l.first_large.power (toLead0 l.j.large_limit) (toLead0 l.k.large_limit) 1
  rw [Nat.zero_mul,Nat.add_zero,show (1:ℕ)+1=2 by rfl] at hd
  have hr := l.k.large_limit
  rw [←l.initial_large] at hr
  have hd' := (hd.lower (by decide : 3<9)).scale (Inertia.marker M)
  rw [mul_zero] at hd'
  have hh := (l.first_outer.lower (by decide : 3<6)).div_common hd' l.outer_limit
    ((l.j.large_limit.pow 2).const_mul _) ((hr.pow 2).const_mul _)
    (mul_pos (Inertia.marker_pos M) (pow_pos l.j.large_pos _)).ne'
  rw [zero_div] at hh
  apply hh.eq l.j.log_value
  rw [l.outer]
  exact l.k.log_value

lemma radial_work : Diff τ 7
    (fun t => lengthAt f t^2*C2 M f t*logRadius M f t)
    (fun t => lengthAt f' t^2*C2 N f' t*logRadius N f' t) 0 := by
  obtain ⟨a,ha⟩ := l.j.quad_lead
  have hh := (l.quad.lower (by decide : 7<9)).mul l.radial_current ha
    (toLead0 l.k.log_limit) rfl (by decide : 4+3=7)
  simpa only [zero_mul,mul_zero,add_zero] using hh

end DuoPlus

end Impact

end Tidal.LongRange

end ThreeBody.Space
