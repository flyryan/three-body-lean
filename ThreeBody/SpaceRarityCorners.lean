module

public import ThreeBody.SpaceRarityHull

/-! # Exact agreement of all four products and rounded endpoints -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Hull

lemma least_eq (i j : ℕ) : least i j=min i j := by unfold least; omega
lemma most_eq (i j : ℕ) : most i j=max i j := by unfold most; omega

lemma order (x y : Hull) : least4 x y ≤ most4 x y := by
  simp only [least4,most4,least_eq,most_eq]
  exact ((min_le_left _ _).trans (min_le_left _ _)).trans
    ((le_max_left _ _).trans (le_max_left _ _))

lemma ceil_int (x u : ℤ) (h : 0<u) : (x+u-1)/u= -(-x/u) := by
  have hh := (Int.ediv_eq_iff_of_pos h).mp (rfl : -x/u= -x/u)
  rw [Int.ediv_eq_iff_of_pos h,neg_mul]
  omega

lemma unit_pos : 0<unit := by decide
lemma unit_int : (unit:ℤ)=Band.unit := by rfl

lemma ceil_nat (x u : ℕ) (h : 0<u) :
    (((x+u-1)/u:ℕ):ℤ)= -(-(x:ℤ)/u) := by
  rw [Int.natCast_ediv,Int.ofNat_sub (show 1≤x+u by omega),Nat.cast_add,Nat.cast_one]
  exact ceil_int _ _ (by exact_mod_cast h)

lemma round (x y b : ℕ) (h : x≤y) :
    (Hull.mk (x/unit) b ((y+unit-1)/unit-x/unit)).band =
      ⟨((x:ℤ)-b*Band.unit)/Band.unit,-((-((y:ℤ)-b*Band.unit))/Band.unit)⟩ := by
  have hu := unit_pos
  have hb : x/unit≤(y+unit-1)/unit := Nat.div_le_div_right (by omega)
  have hn : Band.unit≠0 := by decide +kernel
  rw [band,Band.mk.injEq]
  simp only [Int.ofNat_sub hb,ceil_nat y unit hu,Int.natCast_ediv,unit_int]
  constructor
  · rw [Int.sub_mul_ediv_right _ _ hn]
  rw [neg_sub,sub_eq_add_neg ((b:ℤ)*Band.unit),add_comm _ (-(y:ℤ)),
    Int.add_mul_ediv_right _ _ hn]
  ring

def shift (x y : Hull) := base x y+(unit-bias x y%unit)
def carry (x y : Hull) := bias x y/unit+1

lemma shift_eq (x y : Hull) :
    (shift x y:ℤ)-(carry x y:ℤ)*Band.unit = (base x y:ℤ)-bias x y := by
  have hn := (Nat.mod_lt (bias x y) unit_pos).le
  simp only [shift,carry,Int.ofNat_sub hn,Nat.cast_add,Int.natCast_ediv,Int.natCast_emod,
    Nat.cast_one,unit_int]
  linear_combination -Int.ediv_mul_add_emod (bias x y) Band.unit

lemma low_corner (x y : Hull) :
    ((shift x y + least4 x y:ℕ):ℤ)-(carry x y:ℤ)*Band.unit =
      min (min (x.band.lo*y.band.lo) (x.band.lo*y.band.hi))
          (min (x.band.hi*y.band.lo) (x.band.hi*y.band.hi)) := by
  have he := shift_eq x y
  simp only [least4,least_eq,Nat.cast_add,Nat.cast_min]
  rw [add_sub_right_comm,he]
  simp only [base,bias,l₀,l₁,l₂,l₃,band,Nat.cast_add,Nat.cast_mul]
  simp only [add_min]
  congr 2 <;> ring

lemma high_corner (x y : Hull) :
    ((shift x y + most4 x y:ℕ):ℤ)-(carry x y:ℤ)*Band.unit =
      max (max (x.band.lo*y.band.lo) (x.band.lo*y.band.hi))
          (max (x.band.hi*y.band.lo) (x.band.hi*y.band.hi)) := by
  have he := shift_eq x y
  simp only [most4,most_eq,Nat.cast_add,Nat.cast_max]
  rw [add_sub_right_comm,he]
  simp only [base,bias,l₀,l₁,l₂,l₃,band,Nat.cast_add,Nat.cast_mul]
  simp only [add_max]
  congr 2 <;> ring

theorem band_mul (x y : Hull) : (x*y).band=x.band*y.band := by
  have h := round (shift x y+least4 x y) (shift x y+most4 x y)
    (carry x y) (Nat.add_le_add_left (order x y) _)
  rw [low_corner,high_corner] at h
  exact h

lemma band_pow (x : Hull) (n : ℕ) : (x^n).band=x.band^n := by
  change (power x n).band=Band.power x.band n
  induction n with
  | zero => exact one
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n => rw [power,Band.power,band_mul,ih]

end Hull

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
