module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownPolynomial

/-! # Every normalized ambiguity lies over a root of the eliminant -/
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
namespace ContactSeries
namespace Resolution

lemma curvature_pos (M : Masses) : 0<curvature M := by
  have h₁ := Flyout.left_pos M
  have h₂ := Flyout.right_pos M
  unfold curvature
  positivity

lemma offset_pos (M : Masses) : 0<offset M := by
  apply mul_pos (by norm_num)
  exact sub_pos.mpr ((one_lt_div M.h₁).mpr (by
    unfold Masses.total
    linarith only [M.h₂,M.h₃]))

namespace Standard

variable {d₀ : Frame} (j : Standard M ℓ d₀) (l : d₀.Levels n)
include j l

lemma core : Frame.Base d₀.sqU d₀.sqV d₀.m d₀.K :=
  j.valid.base l.r12 l.r14 l.r16

lemma unequal : contrast M≠0 := by
  rw [←j.shift]
  exact div_ne_zero (mul_ne_zero (j.core l).negative.ne j.valid.plus.ne') j.valid.vne

lemma mix_ratio : d₀.K = curvature M*(-d₀.m)^2 := by
  have hm := (j.core l).negative.ne
  have ha := j.valid.plus.ne'
  have hv := j.valid.vne
  rw [curvature,←j.mix,←j.shift]
  field_simp
  ring

lemma exterior : Frame.pressure d₀.sqU d₀.sqV d₀.m=offset M := by
  rw [Frame.supplies l.r12,j.whole,offset]

lemma location :
    0 < -d₀.m ∧ -d₀.m < 1/16 ∧ curvature M*(-d₀.m)<3/8 := by
  have h := j.core l
  have hm := neg_pos.mpr h.negative
  refine ⟨hm,h.skew_bound,?_⟩
  have h₀ := h.ratio_bound
  rwa [j.mix_ratio l,show curvature M*(-d₀.m)^2/(-d₀.m)=curvature M*(-d₀.m) by
    field_simp] at h₀

open Locator

theorem angles :
    d₀.sqU=meanSq (curvature M) (offset M) (-d₀.m) ∧
    d₀.sqV=diffSq (curvature M) (offset M) (-d₀.m) := by
  obtain ⟨hp,hu,_⟩ := j.location l
  apply solve (det_pos hp hu (curvature_pos M)).ne'
  · rw [←j.exterior l,Frame.pressure]
    ring
  have hx := (j.core l).relation
  rw [Frame.balance,j.mix_ratio l] at hx
  linear_combination -hx

theorem candidate : -d₀.m ∈ candidates (curvature M) (offset M) := by
  obtain ⟨hp,hu,_⟩ := j.location l
  rw [root_iff (offset_pos M)]
  apply root hp.ne' (det_pos hp hu (curvature_pos M)).ne'
  rw [←(j.angles l).1,←(j.angles l).2,←j.mix_ratio l,←j.exterior l,neg_neg]
  exact (j.core l).gravity

end Standard

end Resolution

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
