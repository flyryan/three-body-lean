module

public import ThreeBody.SpaceRarityJoinInterval
public import ThreeBody.SpaceRarityMembers

/-! # Exact interval tests for ratios of integer polynomials -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Critical
open Place.Strip
variable {a b d : ℤ} {x : ℝ} {c : ℕ} {p q : Row}

/-- A one-unit enclosure in the coordinate system used for the derivative tests. -/
def cell (c : ℕ) : Hull := ⟨c,0,1⟩

lemma inside : (cell c).holds x ↔
    (c:ℝ) ≤ x*281474976710656 ∧ x*281474976710656 ≤ (c:ℝ)+1 := by
  norm_num [cell,Hull.holds,Hull.band,Band.contains,Band.unit]

def inCell (a b d : ℤ) (p q : Row) (c : ℕ) :=
  let u := bracket a b d p
  let v := bracket a b d q
  0 < v.1 ∧ (c:ℤ)*v.2 ≤ u.1*281474976710656 ∧
    u.2*281474976710656 ≤ ((c:ℤ)+1)*v.1

lemma cover (hx : Contains a b d x) (h : inCell a b d p q c) :
    0 < Place.Strip.evaluate x q ∧ (cell c).holds (Place.Strip.evaluate x p / Place.Strip.evaluate x q) := by
  have hu := bracket_le hx p
  have hv := bracket_le hx q
  have hp : 0 < ((bracket a b d q).1:ℝ) := Int.cast_pos.mpr h.1
  have hy := hp.trans_le hv.1
  have ha : (c:ℝ)*(bracket a b d q).2 ≤
      ((bracket a b d p).1:ℝ)*281474976710656 := by exact_mod_cast h.2.1
  have hb : ((bracket a b d p).2:ℝ)*281474976710656 ≤
      ((c:ℝ)+1)*(bracket a b d q).1 := by exact_mod_cast h.2.2
  refine ⟨hy,inside.mpr ?_⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ hy,div_le_iff₀ hy]
  exact ⟨(mul_le_mul_of_nonneg_left hv.2 (Nat.cast_nonneg _)).trans
    (ha.trans (mul_le_mul_of_nonneg_right hu.1 (by norm_num))),
    (mul_le_mul_of_nonneg_right hu.2 (by norm_num)).trans
      (hb.trans (mul_le_mul_of_nonneg_left hv.1 (by positivity)))⟩

end Critical

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
