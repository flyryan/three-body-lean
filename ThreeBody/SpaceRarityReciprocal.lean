module

public import ThreeBody.SpaceRarityCorners

/-! # Positive divisors and transport of a certified subdivision -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Hull

lemma inv_corners (a b : ℕ) (ha : 0<a) (hb : a≤b) :
    (Hull.mk (unit*unit/b) 0 ((unit*unit+a-1)/a-unit*unit/b)).band =
      ⟨Band.unit^2/(b:ℤ),-((-Band.unit^2)/(a:ℤ))⟩ := by
  have hx : unit*unit/b ≤ (unit*unit+a-1)/a :=
    (Nat.div_le_div_left hb ha).trans (Nat.div_le_div_right (by omega))
  rw [band,Band.mk.injEq]
  simp only [Int.ofNat_sub hx,ceil_nat (unit*unit) a ha,Int.natCast_ediv,Nat.cast_zero,
    sub_zero,Nat.cast_mul,unit_int,sq]
  simp only [add_sub_cancel,true_and]

lemma band_reciprocal {x : Hull} (hx : 0<x.band.lo) : x.reciprocal.band=x.band.invPos := by
  have ha : x.b<x.a := by simpa only [band,sub_pos,Int.ofNat_lt] using hx
  have h := inv_corners (x.a-x.b) (x.a+x.c-x.b) (by omega) (by omega)
  rw [Int.ofNat_sub ha.le,Int.ofNat_sub (show x.b≤x.a+x.c by omega),Nat.cast_add] at h
  exact h

theorem band_div (x y : Hull) (hy : 0<y.band.lo) : (x/y).band=x.band/y.band := by
  change (x*y.reciprocal).band=x.band*y.band.invPos
  rw [band_mul,band_reciprocal hy]

/-- A test on natural-number enclosures uses the very same box subdivision. -/
def apply (f : Hull → Hull → Hull → Bool) (x y z : Band) :=
  f (get x) (get y) (get z)

lemma transfer {f : Hull → Hull → Hull → Bool} {g : Band → Band → Band → Bool}
    (hf : ∀ x y z, f x y z=g x.band y.band z.band)
    {A B C : Band} (h : Band.Clear (apply f) A B C) : Band.Clear g A B C := by
  intro a b c j ha hb hc
  apply h _ ha hb hc
  intro X Y Z hx hy hz
  rw [apply,hf,get_ok hx,get_ok hy,get_ok hz]
  exact j _ _ _ hx hy hz

end Hull

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
