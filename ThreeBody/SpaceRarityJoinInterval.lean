module

public import ThreeBody.SpaceRarityPrimeDegree
public import Mathlib.Topology.Algebra.Polynomial

/-! # Integer interval enclosures for real polynomial values -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Place.Strip
open Polynomial

/-- Rounded lower product. Both endpoints use the same positive denominator. -/
def bottom (a b d l : ℤ) := min (l*a) (l*b) / d

def bracket (a b d : ℤ) : Row → ℤ × ℤ
  | [] => (0,0)
  | i::f =>
    let h := bracket a b d f
    (i+bottom a b d h.1, i-bottom a b d (-h.2))

def Contains (a b d : ℤ) (x : ℝ) :=
  0<d ∧ 0≤x ∧ (a:ℝ)≤x*d ∧ x*d≤(b:ℝ)

variable {a b d : ℤ} {x : ℝ}

lemma bottom_le (h : Contains a b d x) (l : ℤ) :
    (bottom a b d l : ℝ) ≤ x*l := by
  obtain ⟨hd,_,ha,hb⟩ := h
  have hp : (0:ℝ)<d := by exact_mod_cast hd
  apply (mul_le_mul_iff_left₀ hp).mp
  have hu : (bottom a b d l : ℝ)*d ≤ (min (l*a) (l*b) : ℤ) := by
    exact_mod_cast (Int.ediv_mul_le (min (l*a) (l*b)) hd.ne')
  refine hu.trans ?_
  rw [Int.cast_min,Int.cast_mul,Int.cast_mul,mul_comm x,mul_assoc]
  rcases le_total 0 (l:ℝ) with hh|hh
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left ha hh)
  exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hb hh)

theorem bracket_le (h : Contains a b d x) (f : Row) :
    ((bracket a b d f).1 : ℝ) ≤ evaluate x f ∧ evaluate x f ≤ ((bracket a b d f).2 : ℝ) := by
  induction f with
  | nil => simp [bracket,evaluate]
  | cons i f ih =>
    simp only [bracket,evaluate,Int.cast_add,Int.cast_sub]
    refine ⟨add_le_add le_rfl ((bottom_le h _).trans
      (mul_le_mul_of_nonneg_left ih.1 h.2.1)),?_⟩
    have hu := bottom_le h (-(bracket a b d f).2)
    rw [Int.cast_neg,mul_neg] at hu
    have hz := mul_le_mul_of_nonneg_left ih.2 h.2.1
    linarith only [hu,hz]

end Place.Strip

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
