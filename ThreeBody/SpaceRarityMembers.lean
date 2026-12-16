module

public import ThreeBody.SpaceRarityReciprocal

/-! # Interval rules for derivatives -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Hull

/-- Membership in the represented closed interval. -/
def holds (x : Hull) (a : ℝ) := x.band.contains a

lemma of_get {x : Band} {a : ℝ} (h : x.contains a) : (get x).holds a := by
  unfold holds
  rw [get_ok h]
  exact h

lemma nat (i : ℕ) : (point i).holds (i:ℝ) := by
  have he : (point i).band=Band.point i := by
    simp only [point,band,Band.point,Nat.cast_zero,Nat.cast_mul,sub_zero,add_zero]
    rfl
  rw [holds,he]
  exact Band.nat i

lemma num (i : ℕ) [i.AtLeastTwo] :
    (OfNat.ofNat i : Hull).holds (OfNat.ofNat i) := by
  rw [holds,numeral]
  exact Band.num i

lemma first : (1:Hull).holds 1 := by rw [holds,one]; exact Band.one
lemma nil : (0:Hull).holds 0 := by rw [holds,zero]; exact Band.zero

variable {a b : ℝ} {x y : Hull}

lemma plus_ok (h : x.holds a) (g : y.holds b) : (x+y).holds (a+b) := by
  rw [holds,band_add]; exact Band.add h g

lemma sub_ok (h : x.holds a) (g : y.holds b) : (x-y).holds (a-b) := by
  rw [holds,band_sub]; exact Band.sub h g

lemma neg_ok (h : x.holds a) : (-x).holds (-a) := by
  rw [holds,band_neg]; exact Band.negative h

lemma times_ok (h : x.holds a) (g : y.holds b) : (x*y).holds (a*b) := by
  rw [holds,band_mul]; exact Band.mul h g

lemma div_ok (h : x.holds a) (g : y.holds b) (hp : y.above=true) : (x/y).holds (a/b) := by
  rw [band_above] at hp
  have hy : 0<y.band.lo := of_decide_eq_true hp
  rw [holds,band_div _ _ hy]; exact Band.div h g hy

lemma holds.not_below (h : x.holds a) (h₀ : 0≤a) : x.below=false := by
  rw [band_below]; exact Band.not_below h h₀

lemma holds.not_above (h : x.holds a) (h₀ : a≤0) : x.above=false := by
  rw [band_above]; exact Band.not_above h h₀

lemma holds.not_miss (h : x.holds a) (h₀ : a=0) : x.misses=false := by
  rw [band_misses]; exact Band.not_miss h h₀

lemma holds.above (h : x.holds a) (h₀ : x.above=true) : 0<a := by
  by_contra! hn
  simp [h.not_above hn] at h₀

lemma holds.below (h : x.holds a) (h₀ : x.below=true) : a<0 := by
  by_contra! hn
  simp [h.not_below hn] at h₀

end Hull

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
