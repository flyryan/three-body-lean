module

public import ThreeBody.SpatialCriticalFactor

/-! # The two roots of the quadratic are exchanged by Frobenius -/
@[expose] public section
noncomputable section
open Polynomial
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
namespace Mod71
open Place.Strip

variable {K : Type} [Field K] [CharP K 71] {x : K}

lemma translated (hx : x^2+37*x+9=0) : (x-17)^2= -4 := by
  have h : (71:K)=0 := by simpa using CharP.cast_eq_zero K 71
  linear_combination hx + (4-x)*h

lemma power35 : (4:K)^35=1 := by
  have h : (((4:ℤ)^35-1:ℤ):K)=0 :=
    (CharP.intCast_eq_zero_iff K 71 _).mpr (by decide +kernel)
  simpa only [Int.cast_sub,Int.cast_pow,Int.cast_ofNat,Int.cast_one,sub_eq_zero] using h

lemma exchange (hx : x^2+37*x+9=0) : x^71=34-x := by
  let : ExpChar K 71 := ExpChar.prime (by decide)
  have hp : (x-17)^71=x^71-17 := by
    rw [←frobenius_def,map_sub,map_ofNat,frobenius_def]
  have he : x^71-17= -(x-17) := by
    rw [←hp,show 71=2*35+1 from rfl,pow_succ,pow_mul,translated hx,
      (show Odd 35 from ⟨17,rfl⟩).neg_pow,power35]
    ring
  linear_combination he

lemma exchange_twice (hx : x^2+37*x+9=0) : (x^71)^71=x := by
  let : ExpChar K 71 := ExpChar.prime (by decide)
  rw [exchange hx,←frobenius_def,map_sub,map_ofNat,frobenius_def,exchange hx]
  ring

theorem moved (hx : x^2+37*x+9=0) : (fun z : K => z^71)^[393] x ≠ x := by
  let f : K → K := fun z => z^71
  have he : f^[2] x=x := exchange_twice hx
  have hc : f^[2*196] x=x := by rw [Function.iterate_mul,Function.iterate_fixed he]
  change f^[(2*196)+1] x≠x
  rw [Function.iterate_succ_apply',hc]
  change x^71 ≠ x
  rw [exchange hx]
  intro h
  have ht : (2:K)≠0 := by
    simpa using mt (CharP.cast_eq_zero_iff K 71 2).mp (by decide)
  have hv : (4:K)≠0 := by
    simpa using mt (CharP.cast_eq_zero_iff K 71 4).mp (by decide)
  have ha : 2*(x-17)=0 := by linear_combination -h
  have hb := (mul_eq_zero.mp ha).resolve_left ht
  have hd := translated hx
  rw [hb,zero_pow (by decide)] at hd
  exact (neg_ne_zero.mpr hv) hd.symm

end Mod71
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
