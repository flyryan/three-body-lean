module

public import Axis.Axial

/-! A candidate pole of the scalar potential, over a valued field. -/
@[expose] public section
noncomputable section
namespace Axis
variable {E Γ : Type} [Field E] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation E Γ} {B : Subfield E} {x y z t : E} {r s : Γ}


variable {ι : Type}
open Finset

def lineWeight (w d a : ι → E) (i : ι) : E := w i*a i/(d i)^3
structure Span (B : Subfield E) (s : Finset ι)
    (X d w : ι → E) (i j : ι) (a c : ι → E) : Prop where
  fixed₁ : ∀ k∈s, a k∈B
  fixed₂ : ∀ k∈s, c k∈B
  repr : ∀ k∈s, X k=a k*X i+c k*X j
  left : ∑ k∈s, lineWeight w d a k=0
  right : ∑ k∈s, lineWeight w d c k=0

structure Pole (v : Valuation E Γ) (B : Subfield E) (s : Finset ι)
    (X d w : ι → E) (P : E) : Prop where
  h : Zone v B
  fixed : P ∈ B
  weights : ∀ i∈s, w i ∈ B
  nonzero : ∀ i∈s, w i ≠ 0
  dist : ∀ i∈s, d i ^ 2 = 1-X i ^ 2
  apart : ∀ i∈s, d i ≠ 0
  inj : Set.InjOn (fun i => X i ^ 2) s
  size : s.card ≤ 6
  small : ∃ i∈s, v (d i)<1
  four : (s.filter fun i => v (d i)<1).card ≤ 4
  potential : ∑ i∈s, w i * X i / d i = P
  force : ∑ i∈s, lineWeight w d X i = 0
  span : ∀ i∈s, ∀ j∈s, i≠j → v (d i)<1 → v (d j)<1 →
    ∃ a c, Span B s X d w i j a c

namespace Pole
variable {s₀ : Finset ι} {X d w : ι → E} {P : E}
variable (u : Pole v B s₀ X d w P)
include u

theorem xBound {i : ι} (a : i∈s₀) : v (X i) ≤ max 1 (v (d i)) := by
  have e : X i ^ 2 = 1-d i ^ 2 := by rw [u.dist i a];ring
  apply le_of_pow_le_pow_left₀ (n:=2) (by decide) zero_le
  rw [←map_pow,e]
  apply v.map_sub_le
  · rw [map_one];exact one_le_pow₀ (le_max_left _ _)
  · rw [map_pow]
    exact pow_le_pow_left₀ zero_le (le_max_right _ _) _

theorem unit {i : ι} (a : i∈s₀) (b : v (d i)<1) : v (X i)=1 := by
  have k : v ((X i)^2-1)<1 := by
    rw [v.map_sub_swap,←u.dist i a,map_pow]
    have e := mul_lt_mul_of_pos_right b (v.pos_iff.mpr (u.apart i a))
    rw [one_mul,←pow_two] at e
    exact e.trans b
  have g := same k (map_one v)
  rw [map_pow] at g
  exact (pow_left_strictMonoOn₀ (n:=2) (by decide)).injOn zero_le zero_le (g.trans (one_pow _).symm)

theorem measure {i : ι} (a : i∈s₀) :
    v (lineWeight w d X i) = v (X i) / v (d i)^3 := by
  rw [lineWeight,map_div₀,map_mul,u.h.fixed (u.weights i a) (u.nonzero i a),
    one_mul,map_pow]
end Pole
end Axis
