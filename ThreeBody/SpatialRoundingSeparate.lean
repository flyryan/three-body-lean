module

public import ThreeBody.SpatialRoundingBoundary

/-! # Two successful grids force a strict separation margin -/
@[expose] public section
open Set
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading
namespace Grid
open Rarity.Cut Rarity.Cut.Farey
variable {a b c d i j k n m D : ℕ} {q p l r u v : ℚ} {x y ε G : ℝ} {M : Masses}

/-- If the finer scale is an even multiple, the older boundary is a new
grid point. A change of code on both scales forces a gap larger than
half of one fine cell. -/
theorem twice (hr : 0≤r) (ha : nearest a l<nearest a r)
    (hb : nearest b l<nearest b r) (he : b=2*m*a) :
    1 < 2*(b:ℚ)*(r-l) := by
  obtain ⟨j,h₁,h₂⟩ := line hr ha
  obtain ⟨k,g₁,g₂⟩ := line hr hb
  have hm : 0<m := by
    by_contra! hn
    obtain rfl : m=0 := by omega
    simp [he,nearest] at hb
  let t := m*(2*j+1)
  have hl : 2*(b:ℚ)*l<2*(t:ℚ) := by
    rw [he]
    simp only [t,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
    linarith only [mul_lt_mul_of_pos_left h₁ (by positivity : (0:ℚ)<2*m)]
  have hu : 2*(t:ℚ)≤2*(b:ℚ)*r := by
    rw [he]
    simp only [t,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
    linarith only [mul_le_mul_of_nonneg_left h₂ (by positivity : (0:ℚ)≤2*m)]
  rcases le_or_gt t k with hk|hk
  · have h : (t:ℚ)≤k := by exact_mod_cast hk
    linarith only [hl,g₂,h]
  have h : (k:ℚ)+1≤t := by exact_mod_cast Nat.succ_le_of_lt hk
  linarith only [hu,g₁,h]

theorem later (hl : 0≤l) (hlr : l≤r)
    (ha : nearest a l<nearest a r) (hb : nearest b l<nearest b r)
    (he : b=2*m*a) (hc : 2*b≤c) :
    nearest c l<nearest c r := by
  apply apart hl
  have hx : (2:ℚ)*b≤c := by exact_mod_cast hc
  exact (twice (hl.trans hlr) ha hb he).le.trans
    (mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr hlr))

end Grid
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading
