module

public import ThreeBody.SpatialGaloisDifference
public import ThreeBody.SpaceRarityJoinInterval

/-! # A single integer pass bounds all divided differences on an interval -/
@[expose] public section
noncomputable section
open Polynomial
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
namespace Mod71
open Place.Strip

open Place.Strip

/-- First component bounds the value from below. Second component bounds
every divided difference from below, including the derivative. -/
def floors (a b d : ℤ) : Row → ℤ × ℤ
  | [] => (0,0)
  | i::l =>
    let t := floors a b d l
    (i+bottom a b d t.1, t.1+bottom a b d t.2)

variable {a b d : ℤ} {x y : ℝ}

lemma floors_le (hx : Contains a b d x) (hy : Contains a b d y) (l : Row) :
    ((floors a b d l).1:ℝ) ≤ Place.Strip.evaluate x l ∧
    ((floors a b d l).2:ℝ) ≤ cross x y l := by
  induction l with
  | nil => simp [floors,Place.Strip.evaluate,cross]
  | cons i l ih =>
    rw [floors,Place.Strip.evaluate,cross]
    simp only [Int.cast_add]
    refine ⟨add_le_add le_rfl ((bottom_le hx _).trans
      (mul_le_mul_of_nonneg_left ih.1 hx.2.1)),add_le_add ih.1 ?_⟩
    exact (bottom_le hy _).trans (mul_le_mul_of_nonneg_left ih.2 hy.2.1)

theorem secant_positive {l : Row} (ok : 0<(floors a b d l).2)
    (hx : Contains a b d x) (hy : Contains a b d y) : 0<cross x y l :=
  (Int.cast_pos.mpr ok).trans_le (floors_le hx hy l).2

theorem secant_unique {l : Row} (ok : 0<(floors a b d l).2)
    (hx : Contains a b d x) (hy : Contains a b d y)
    (h₁ : Place.Strip.evaluate x l = 0) (h₂ : Place.Strip.evaluate y l = 0) :
    x=y := by
  have h := cross_mul x y l
  rw [h₁,h₂,sub_self] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (secant_positive ok hx hy).ne')

end Mod71
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
