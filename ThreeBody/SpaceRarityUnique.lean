module

public import ThreeBody.SpaceRaritySpread

/-! # Uniqueness of the positive offset over each projected value -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

open Locator
variable {k r s t : ℝ}

lemma small_eq (k r t : ℝ) : small k r t = spread r t (k*t) := by
  unfold small spread
  ring

lemma square_increases (hk : 0<k) (hr : 0<r) (hrs : r<s)
    (u : Room k r t) (v : Room k s t) :
    (small k r t*r)^2 < (small k s t*s)^2 := by
  have hs := hr.trans hrs
  have h : 0<spread r t (k*t)*r := mul_pos (spread_pos hk u) hr
  have he : spread r t (k*t)*r < spread s t (k*t)*s := by
    have h₁ := slope_pos hk hr u
    have h₂ := slope_pos hk hs v
    unfold spread at *
    linarith only [mul_pos (sub_pos.mpr hrs) (add_pos h₁ h₂)]
  rw [small_eq,small_eq]
  nlinarith only [h,he]

lemma large_decreases (hk : 0<k) (hr : 0<r) (hrs : r<s)
    (u : Room k r t) : large k s t < large k r t := by
  have he : t≤1/30 := by linarith only [hr,pressure_bound hk u]
  have hf := angle_le u.time he hr (spread_pos hk u)
  have hl : -63-375*t+525*(k*t)*t<0 := by
    linarith only [u.time,mul_le_mul_of_nonneg_right hf.le u.time.le]
  unfold large
  linarith only [mul_neg_of_pos_of_neg (sub_pos.mpr hrs) hl]

lemma no_larger (hk : 1<k) (hr : 0<r) (u : Room k r t) (v : Room k s t) :
    ¬r<s := by
  intro hrs
  have hk₀ := zero_lt_one.trans hk
  have hd := Locator.det_pos u.time u.early hk₀
  have h₁ := (root_iff hr).mp (u.root hk₀ hr)
  have h₂ := (root_iff (hr.trans hrs)).mp (v.root hk₀ (hr.trans hrs))
  have ht := u.time
  have hf : 0<278784*(4*k-3)^3*t^4 := by
    have : 0<4*k-3 := by linarith only [hk]
    positivity
  have hw := mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_left (large_decreases hk₀ hr hrs u) hf) hd
  unfold test at h₁ h₂
  linarith only [h₁,h₂,hw,square_increases hk₀ hr hrs u v]

/-- No projected value can stand for two different positive offsets.
This uses the speed constraint as well as the scale equation. -/
theorem offset_unique (hk : 1<k) (hr : 0<r) (hs : 0<s)
    (u : Room k r t) (v : Room k s t) : r=s :=
  le_antisymm (le_of_not_gt (no_larger hk hs v u)) (le_of_not_gt (no_larger hk hr u v))

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
