module

public import ThreeBody.SpaceRaritySwitchBounds

/-! # Rational bounds in ordinary mass fractions -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc

/-- Convert the parameter to the smaller share of the two lighter masses. -/
def toShare (k : ℝ) := (1-(Real.sqrt (4*k-3))⁻¹)/2

variable {a b k t : ℝ}

lemma share_den (hk : 1<k) : 0<Real.sqrt (4*k-3) :=
  Real.sqrt_pos.mpr (by linarith only [hk])

lemma share_square (hk : 1<k) : (1-2*toShare k)^2*(4*k-3)=1 := by
  have hp := share_den hk
  rw [show 1-2*toShare k=(Real.sqrt (4*k-3))⁻¹ by unfold toShare; ring,
    inv_pow,Real.sq_sqrt (by linarith only [hk]),inv_mul_cancel₀ (by linarith only [hk])]

lemma share_half (hk : 1<k) : toShare k<1/2 := by
  unfold toShare
  linarith only [inv_pos.mpr (share_den hk)]

lemma share_left (hk : 1<k) (hl : t<1/2) (hs : 1<(1-2*t)^2*(4*k-3)) :
    t<toShare k := by
  have hj := (mul_lt_mul_iff_left₀ (show 0<4*k-3 by linarith only [hk])).mp
    ((share_square hk).trans_lt hs)
  nlinarith only [hl,share_half hk,hj]

lemma share_right (hk : 1<k) (hl : t<1/2) (hs : (1-2*t)^2*(4*k-3)<1) :
    toShare k<t := by
  have hj := (mul_lt_mul_iff_left₀ (show 0<4*k-3 by linarith only [hk])).mp
    (hs.trans_eq (share_square hk).symm)
  nlinarith only [hl,share_half hk,hj]

lemma share_strict {i j : ℝ} (hi : 1 < i) (h : i < j) : toShare i < toShare j := by
  apply share_left (hi.trans h) (share_half hi)
  have hp : 0<(1-2*toShare i)^2 := by
    apply sq_pos_of_pos
    linarith only [share_half hi]
  exact (share_square hi).symm.trans_lt
    (mul_lt_mul_of_pos_left (by linarith only [h]) hp)

theorem Crossing.percent (h : Crossing a) :
    41668172271/100000000000<toShare a ∧ toShare a<41668172272/100000000000 := by
  have hk : 1<a := by linarith only [h.lower]
  exact ⟨share_left hk (by norm_num) (by linarith only [h.bounds.1]),
    share_right hk (by norm_num) (by linarith only [h.bounds.2])⟩

theorem Fold.percent (h : Fold b) :
    41873980355/100000000000<toShare b ∧ toShare b<41873980358/100000000000 := by
  have hk : 1<b := by linarith only [h.inside.1]
  exact ⟨share_left hk (by norm_num) (by linarith only [h.bounds.1]),
    share_right hk (by norm_num) (by linarith only [h.bounds.2])⟩

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
