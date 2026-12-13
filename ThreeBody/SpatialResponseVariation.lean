module

public import ThreeBody.SpatialResponseSlope

/-! # Transferring the accuracy margin from a fixed prediction to the moving one -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Newton.Family
open Enclosures.TestFlight (problem)
variable {M : Masses} {Q V X Y : Triple3} {D : Set ℝ} {F : ℝ → Triple3}
  {a r : ℝ} {ε δ : ℚ}

open Seven

lemma slope_nonneg (l : List ℤ) : 0 ≤ (slope l : ℝ) := by
  induction l with
  | nil => simp [slope]
  | cons c l ih =>
    rw [slope,Int.cast_add]
    have hs := tail_bound (show |(0:ℝ)| ≤ 1 by norm_num) (c::l)
    exact add_nonneg ((abs_nonneg _).trans hs) ih

theorem center_move {o : Output} {x : ℝ} (h : safeSlope o)
    (hx : |x-(1/2)| ≤ 1/2^85) :
    |o.center x - o.center (1/2)| ≤ o.width/12 := by
  have h₁ : |x| ≤ 1 := by
    rw [abs_le] at hx ⊢
    constructor <;> linarith
  have h₂ := (variation h₁ (by norm_num : |(1:ℝ)/2| ≤ 1) o.tail).trans
    (mul_le_mul_of_nonneg_right hx (slope_nonneg _))
  have h₃ : 12*(slope o.tail:ℝ) ≤ (o.radius:ℝ)*2^85 := by
    unfold safeSlope at h
    exact_mod_cast h
  rw [Output.center, Output.center, ←sub_div, add_sub_add_left_eq_sub,abs_div,
    abs_of_pos base_pos,Output.width,div_right_comm]
  exact (div_le_div_of_nonneg_right (by linarith only [h₂,h₃]) base_pos.le)

theorem center_quarter {o : Output} {x y : ℝ} (h : safeSlope o)
    (hx : |x-(1/2)| ≤ 1/2^85) (hy : |y - o.center (1/2)| < o.width/6) :
    |y - o.center x| < o.width/4 := by
  refine (abs_sub_le y (o.center (1/2)) (o.center x)).trans_lt ?_
  rw [abs_sub_comm (o.center (1/2))]
  linarith only [hy,center_move h hx]

end Newton.Family

end ThreeBody.Space
