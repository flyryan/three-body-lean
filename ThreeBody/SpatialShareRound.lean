module

public import ThreeBody.SpatialShareTest

/-! # Deterministic rounding to a fixed grid -/
@[expose] public section
open Set
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
namespace Reading
open Cut.Farey
variable {s p : ℚ} {b c x y ε : ℝ} {j n m : ℕ}

/-- The reported integer after scaling by j and rounding to the nearest
integer, with a half rounded up. For n places in base m take j=m^n. -/
def nearest (j : ℕ) (s : ℚ) : ℕ := ⌊j*s+1/2⌋₊

lemma ordered (j : ℕ) : Monotone (nearest j) := by
  intro s p hh
  apply Nat.floor_mono
  exact add_le_add_left (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg j)) _

lemma apart (hl : 0≤s) (hg : 1≤(j:ℚ)*(p-s)) : nearest j s<nearest j p := by
  have ht := Nat.floor_le (by positivity : (0:ℚ)≤j*s+1/2)
  have hu := Nat.lt_floor_add_one ((j:ℚ)*p+1/2)
  unfold nearest
  suffices H : (↑⌊(j:ℚ)*s+1/2⌋₊:ℚ)<↑⌊(j:ℚ)*p+1/2⌋₊ from by exact_mod_cast H
  linarith only [ht,hu,hg]

theorem fine (hj : 1562381055≤j) : Works (nearest j) := by
  rw [criterion (ordered j)]
  have hw : 1≤(1562381055:ℚ)*(west.right-west.left) := by
    norm_num [west,Box.left,Box.right]
  have he : 1≤(1562381055:ℚ)*(east.right-east.left) := by
    norm_num [east,Box.left,Box.right]
  have hn : (1562381055:ℚ)≤j := by exact_mod_cast hj
  exact ⟨apart (by norm_num [west,Box.left])
      (hw.trans (mul_le_mul_of_nonneg_right hn (sub_nonneg.mpr west_unit.ordered.le))),
    apart (by norm_num [east,Box.left])
      (he.trans (mul_le_mul_of_nonneg_right hn (sub_nonneg.mpr east_unit.ordered.le)))⟩

/-- Return the prediction from the rounded integer z alone. -/
def predict (j z : ℕ) : ℕ := read (nearest j) z

theorem prediction (h : Pair s b c) (hj : Works (nearest j)) :
    Tally b c (predict j (nearest j s)) :=
  correct (ordered j) ((criterion (ordered j)).mp hj) h

end Reading
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
