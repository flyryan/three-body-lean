module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownPositive

/-! # The positive reciprocal chart cannot contain a tie -/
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

lemma lower_sum (j : Candidate 1 a b T D) : 1/3≤a+b := by
  have ha := j.first
  have hb := j.second
  have ht := j.time
  have hd := j.mix
  let k := 75-125*a-375*b+63*b*T
  have he : 0 = 225-525*(a+b)+D*T*k := by
    unfold k
    linarith only [j.balance]
  by_contra! hx
  have hk : k < 0 := by
    by_contra! hn
    linarith only [he,hx,mul_nonneg (mul_pos hd ht).le hn]
  have hu : T<50/21 := by
    by_contra! hn
    unfold k at hk
    linarith only [hx,hk,mul_le_mul_of_nonneg_left hn hb.le,ha]
  have h₁ : -50+21*T ≤ k := by
    unfold k
    linarith only [mul_le_mul_of_nonneg_left hx.le (show 0≤375-63*T by linarith only [hu]),
      mul_nonneg ha.le (show 0≤250-63*T by linarith only [hu])]
  have h₂ := mul_le_mul_of_nonpos_right (mul_lt_of_lt_one_left ht j.small).le hk.le
  linarith only [he,hx,h₂,mul_le_mul_of_nonneg_left h₁ ht.le,sq_nonneg (21*T-25)]

lemma bounds (j : Candidate 1 a b T D) : T<2 ∧ a<1/100 := by
  have ha := j.first
  have hb := j.second
  have ht := j.time
  have hp := j.press
  have h₁ : pushValue 1 a b T ≤ 40/3-11*T := by
    unfold pushValue
    linarith only [ha,lower_sum j,mul_le_mul_of_nonneg_left (lower_sum j) ht.le]
  have h₂ : T < 2 := by linarith only [h₁,hp]
  have h₃ : T*pushValue 1 a b T ≤ 5 := by
    linarith only [mul_le_mul_of_nonneg_left h₁ ht.le,sq_nonneg (33*T-20)]
  have h₄ : b*T*T*pushValue 1 a b T ≤ 10 := by
    rw [mul_assoc (b*T) T]
    have h₅ : b*T≤2 := le_trans
      (mul_le_of_le_one_left ht.le (by linarith only [j.total,ha])) h₂.le
    exact (mul_le_mul h₅ h₃ (mul_pos ht hp).le (by norm_num)).trans (by norm_num)
  have h₆ := pow_le_pow_left₀ (by positivity) h₄ 2
  exact ⟨h₂,by linarith only [basic j,h₆]⟩

/-- The implied average of two squared speeds would be negative. -/
theorem forward (j : Candidate 1 a b T D) : False := by
  obtain ⟨ht,ha⟩ := bounds j
  have hc := certificate_pos j.first ha j.time ht j.mix j.small
  rw [certificate_eq j ht] at hc
  have hd := j.mix
  have ht₀ := j.time
  have hs := j.speed
  have hn : 0 ≤ 144000*(factor T D)^2*T^3*D*Frame.speed a b (1/T) (1/(T^2*D)) := by
    positivity
  linarith only [hc,hn]

end Wide

end Resolution

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
