module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownWide

/-! # A direct contradiction at large negative skew -/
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

namespace Wide

variable {a b T D : ℝ}

/-- Remove the constant part of the scaled pressure. When b is large,
the fourteenth row itself bounds T below. -/
lemma reverse_offset (j : Candidate (-1) a b T D) (ht : T ≤ 7/2) :
    (50-36*T)*b+T≤30 := by
  have ha := j.first
  have hb := j.second
  have ht₀ := j.time
  have hb₁ : b ≤ 1 := by linarith only [ha,j.total]
  by_cases h₀ : 4/7 ≤ T
  · rcases le_total (50-36*T) 0 with h|h
    · linarith only [ht,mul_nonpos_of_nonpos_of_nonneg h hb.le]
    linarith only [h₀,mul_le_mul_of_nonneg_left hb₁ h]
  have h₁ : 0<50-36*T := by linarith only [h₀]
  by_cases h₂ : b ≤ 3/5
  · linarith only [ht₀,mul_le_mul_of_nonneg_left h₂ h₁.le]
  let k := -75+375*b+63*b*T
  have hk : 0<k := by
    unfold k
    linarith only [h₂,mul_pos hb ht₀]
  have hu : 0<525-125*D*T := by linarith only [h₀,mul_lt_of_lt_one_left ht₀ j.small]
  have hc : 0<225-525*b+T*k := by
    have hd := mul_lt_mul_of_pos_right (mul_lt_of_lt_one_left ht₀ j.small) hk
    unfold k at *
    linarith only [j.balance,mul_pos hu ha,hd]
  have hk₁ : k ≤ 411*b-75 := by
    unfold k
    linarith only [mul_lt_mul_of_pos_left (lt_of_not_ge h₀) hb]
  have hm : b < 4/5 := by
    linarith only [hc,hk₁,mul_lt_mul_of_pos_right (lt_of_not_ge h₀) hk]
  have hv : 1/2<T := by
    by_contra! hl
    linarith only [hc,hk₁,h₂,mul_le_mul_of_nonneg_right hl hk.le]
  linarith only [hm,h₀,mul_le_mul_of_nonneg_left hm.le h₁.le,hv]

/-- A direct angular obstruction on the large negative branch. -/
theorem reverse (j : Candidate (-1) a b T D) (ht : T≤7/2) : False := by
  have ha := j.first
  have hb := j.second
  have ht₀ := j.time
  have hq := j.press
  have ho := reverse_offset j ht
  have h₀ : pushValue (-1) a b T ≤ (150-36*T)*a := by
    unfold pushValue
    linarith only [ho]
  have h₁ : T^2*(150-36*T) ≤ 400 := by
    linarith only [mul_nonneg (sq_nonneg (T-25/9))
      (show 0 ≤ 36*T+50 by positivity)]
  have h₂ : b*T*T*pushValue (-1) a b T ≤ 400*a*b := by
    linarith only [mul_le_mul_of_nonneg_left h₀ (show 0≤b*T^2 by positivity),
      mul_le_mul_of_nonneg_right h₁ (mul_pos ha hb).le]
  have h₃ : 4*a*b ≤ 1-b := by
    have h : 0≤1-a-b := by linarith only [j.total]
    have h' : 1-a-b≤1 := by linarith only [ha,hb]
    linarith only [j.bound,ha,mul_le_of_le_one_right h h']
  have h₄ : 16*a*b^2≤1 := by
    linarith only [mul_le_mul_of_nonneg_right h₃ hb.le,sq_nonneg (2*b-1)]
  have h₅ := pow_le_pow_left₀ (by positivity) h₂ 2
  linarith only [basic j,h₅,mul_le_mul_of_nonneg_right h₄ ha.le,ha]

end Wide

end Resolution
end ContactSeries
end Impact

end Tidal.LongRange

end ThreeBody.Space
