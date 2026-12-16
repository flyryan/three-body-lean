module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownForward
public import ThreeBody.SpaceFlyoutCoulombImpactKnownReverse

/-! # Only a small negative skew can survive sixteen rows -/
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

namespace Frame.Base

variable {a b m K : ℝ}

lemma negative (j : Base a b m K) : m < 0 := by
  rcases lt_trichotomy m 0 with h|h|h
  · exact h
  · subst m
    have hs := j.positive
    have he := j.relation
    unfold pressure at hs
    unfold balance at he
    have hk : 0<K := (sq_nonneg _).trans_lt j.mix
    have hn : 525*(a+b)-225<0 := by linarith only [hs]
    linarith only [he,j.second,mul_neg_of_neg_of_pos hn hk]
  exact (Wide.forward (Wide.transfer j (s:=1) (by norm_num) (one_div_pos.mpr h)
    (by rw [one_div,one_div,inv_inv]))).elim

lemma small (j : Base a b m K) : a+b<1/36 := by
  by_contra! hn
  have hm := negative j
  have hq := j.positive
  unfold pressure at hq
  have h₀ : 0<15*a+5*b-3 := by
    by_contra! hz
    linarith only [hn,hq,mul_nonneg_of_nonpos_of_nonpos hm.le hz]
  have h₁ : 7/24 < -m := by
    by_contra! hz
    linarith only [hq,j.second,j.total,mul_le_mul_of_nonneg_right hz h₀.le]
  have ht : (0:ℝ)<(-1)/m := div_pos_of_neg_of_neg (by norm_num) hm
  have ht' : (-1)/m≤7/2 := by
    rw [div_le_iff_of_neg hm]
    linarith only [h₁]
  have h : m = (-1)/((-1)/m) := by field_simp
  exact Wide.reverse (Wide.transfer j (s:=-1) (by norm_num) ht h) ht'

lemma mild (j : Base a b m K) : pressure a b m < 1 := by
  have hz : 15*a+5*b-3<0 := by linarith only [j.second,j.small]
  unfold pressure
  linarith only [j.first,j.second,mul_pos_of_neg_of_neg j.negative hz]

lemma skew_bound (j : Base a b m K) : -m<1/16 := by
  have hq := j.positive
  unfold pressure at hq
  have hz : 15*a+5*b-3≤-2 := by linarith only [j.second,j.small]
  linarith only [hq,j.first,j.second,mul_le_mul_of_nonpos_left hz j.negative.le]

lemma ratio_bound (j : Base a b m K) : K/(-m) < 3/8 := by
  have he := j.relation
  unfold balance at he
  have hn := j.negative
  have hu := (sq_nonneg m).trans_lt j.mix
  have hx : 525*(a+b)-225< -200 := by linarith only [j.small]
  have hy : 0 < 125*a+375*b := by linarith only [j.first,j.second]
  apply (div_lt_iff₀ (neg_pos.mpr hn)).mpr
  linarith only [he,j.second,mul_lt_mul_of_pos_right hx hu,mul_neg_of_pos_of_neg hy hn]

end Frame.Base

theorem Frame.Valid.outsider {d₀ : Frame} (j : d₀.Valid) (h₁ : d₀.eq12=0) (h₂ : d₀.eq14=0)
    (h₃ : d₀.eq16=0) : d₀.G < 12/11 := by
  have h := (j.base h₁ h₂ h₃).mild
  rw [Frame.supplies h₁] at h
  linarith only [h]

end Resolution

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
