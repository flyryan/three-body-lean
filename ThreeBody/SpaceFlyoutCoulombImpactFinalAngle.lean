module

public import ThreeBody.SpaceFlyoutCoulombImpactEvenObstruction

/-! # Removing the two angular exceptions -/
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
lemma speed_iff :
    (⟪deriv (jacobi M f) τ,d⟫^2=⟪deriv (jacobi M f') τ,w⟫^2) ↔
    directedFifth M f τ d=directedFifth M f' τ w := by
  have hr : 0 < reach M f τ := l.j.radius_pos
  rw [←l.paired,directionSpeed,directionSpeed,←l.reach_aligned]
  simp only [mul_right_inj' (a2_pos M).ne',div_left_inj₀ (pow_pos hr 5).ne',
    mul_right_inj' (show (3:ℝ)/2 ≠ 0 by norm_num)]

lemma speed_sq :
    ⟪deriv (jacobi M f) τ,d⟫^2=⟪deriv (jacobi M f') τ,w⟫^2 := by
  have hg := l.angle_sq
  by_cases hz : ⟪jacobi M f τ,d⟫=0
  · have hw : ⟪jacobi M f' τ,w⟫=0 := by nlinarith
    apply l.speed_iff.mpr
    simp [directedFifth,L5,hz,hw]
  have hp := congrArg (fun a : ℝ => a^2) l.antenna
  rw [mul_pow,mul_pow,←hg] at hp
  exact mul_left_cancel₀ (pow_ne_zero 2 hz) hp

lemma fifth (hm : M.m₂≠M.m₃) :
    L5 ⟪jacobi M f τ,d⟫ (reach M f τ^2)=L5 ⟪jacobi M f' τ,w⟫ (reach M f τ^2) := by
  have he := l.speed_iff.mp l.speed_sq
  have hr : 0 < reach M f τ := l.j.radius_pos
  rw [directedFifth,directedFifth,←l.reach_aligned] at he
  exact (div_left_inj₀ (pow_pos hr 11).ne').mp (mul_left_cancel₀ (a5_nz hm) he)

omit l in
lemma fifth_nodal {z S : ℝ} (h : 5*z^2=3*S) :
    L5 z S = -27/50 * S^2*z := by
  unfold L5
  linear_combination z/8*(63/5*z^2-161/25*S)*h

lemma direction (hm : M.m₂ ≠ M.m₃) :
    ⟪jacobi M f τ,d⟫=⟪jacobi M f' τ,w⟫ := by
  by_cases h : Nodal (jacobi M f τ) d
  · change 5*⟪jacobi M f τ,d⟫^2=3*(reach M f τ^2) at h
    have h' := h
    rw [l.angle_sq] at h'
    have hr : 0 < reach M f τ := l.j.radius_pos
    have he := l.fifth hm
    rw [fifth_nodal h,fifth_nodal h'] at he
    exact mul_left_cancel₀ (mul_ne_zero (by norm_num) (by positivity)) he
  exact l.same.eight.projection l.j l.k hm h

lemma normal (hm : M.m₂ ≠ M.m₃) :
    ⟪deriv (jacobi M f) τ,d⟫=⟪deriv (jacobi M f') τ,w⟫ := by
  have hg := l.direction hm
  by_cases hz : ⟪jacobi M f τ,d⟫=0
  · have h := l.odd_equal
    have hr : 0 < reach M f τ := l.j.radius_pos
    rw [directionalSkew,directionalSkew,←l.reach_aligned,←hg,hz] at h
    have he := mul_left_cancel₀ (a3_nz hm) ((div_left_inj₀ (pow_pos hr 7).ne').mp h)
    simp only [H3,zero_pow (by decide : (2:ℕ)≠0),mul_zero,zero_sub,zero_mul,sub_zero] at he
    exact mul_left_cancel₀ (neg_ne_zero.mpr (by positivity))
      ((div_left_inj₀ (by norm_num : (2:ℝ)≠0)).mp he)
  have ha := l.antenna
  rw [←hg] at ha
  exact mul_left_cancel₀ hz ha

end Twin

end Impact

end Tidal.LongRange

end ThreeBody.Space
