module

public import ThreeBody.SpaceLocalJet

/-! # Soundness of the truncated product including the moving error term -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Local
open Arithmetic
variable {M : Masses} {e t s x y z : ℝ} {k n m r j : ℕ}

lemma round_product {p : Coeff} {v : ℝ}
    (hx : x ∈ Icc (0:ℝ) 1) (hm : |unit k * v - ev p x| ≤ r * weight m x) :
    |v - ev (down k (p.take n)) x| ≤
      ((up k (cost (p.drop n) + r) + n : ℕ):ℝ) * weight m x := by
  have hw := (weight_bounds m hx).1
  have hs : 0 ≤ (cost (p.drop n):ℝ) + n*unit k :=
    add_nonneg (by positivity) (mul_nonneg (by positivity) (unit_pos _).le)
  have hp := (abs_sub_le (unit k * v) (ev p x) _
    ).trans (add_le_add hm (cut_bound p k n hx))
  have hu := up_bound k (cost (p.drop n)+r)
  rw [Nat.cast_add] at hu
  apply le_of_mul_le_mul_left _ (unit_pos k)
  rw [show unit k * |v - ev (down k (p.take n)) x| =
      |unit k * v - unit k * ev (down k (p.take n)) x| by
        rw [←mul_sub,abs_mul,abs_of_pos (unit_pos k)]]
  refine hp.trans ?_
  rw [Nat.cast_add]
  linarith only [mul_le_mul_of_nonneg_right hu (zero_le_one.trans hw),
    mul_le_mul_of_nonneg_left hw hs]

variable {C : Config} {a b : Jet}

theorem Inside.product (hx : x ∈ Icc (0:ℝ) 1) (ha : Inside C x a y)
    (hb : Inside C x b z) :
    Inside C x (Local.product C a b) (y*z) := by
  have h := ha.raw_product hx hb
  rw [show unit C.bits * y * (unit C.bits * z) = unit C.bits * (unit C.bits * (y*z))
    by ring] at h
  exact round_product hx h

theorem models (C : Config) (hx : x ∈ Icc (0:ℝ) 1) :
    Models (ops C) (Inside C x) :=
  ⟨inside_literal C hx,fun ha hb => ha.combine hb,fun ha hb => ha.difference hb,
   fun ha hb => ha.product hx hb⟩

lemma jet_bound (hx : x ∈ Icc (0:ℝ) 1) (h : Inside C x a y) :
    |unit C.bits * y| ≤ ((cost a.p + a.rad : ℕ):ℝ)*weight C.growth x := by
  have hw := (weight_bounds C.growth hx).1
  have h₁ := abs_sub_abs_le_abs_sub (unit C.bits*y) (ev a.p x)
  have h₂ := mul_le_mul_of_nonneg_left hw (show (0:ℝ) ≤ cost a.p by positivity)
  rw [Nat.cast_add]
  unfold Inside at h
  linarith only [h₁,h₂,ev_bound a.p hx,h]

end Local

end ThreeBody.Space
