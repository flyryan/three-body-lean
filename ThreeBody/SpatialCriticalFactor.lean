module

public import ThreeBody.SpatialCriticalPolynomial

/-! # The reduction modulo 71 splits into a quadratic and a degree 399 factor -/
@[expose] public section
noncomputable section
open Polynomial
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
namespace Mod71
open Place.Strip

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

lemma factor_identity :
    Place.Strip.check 71 (plus full (times (-1) (Place.Strip.prod quadratic rest)))=true := by
  decide +kernel

lemma factor {S : Type} [CommRing S] [CharP S 71] (x : S) :
    Place.Strip.evaluate x full = Place.Strip.evaluate x quadratic * Place.Strip.evaluate x rest := by
  have h := check_ok factor_identity x
  rw [evaluate_plus,evaluate_times,evaluate_prod,Int.cast_neg,Int.cast_one,
      neg_one_mul,←sub_eq_add_neg,sub_eq_zero] at h
  exact h

lemma quad_eval {S : Type} [CommRing S] (x : S) :
    Place.Strip.evaluate x quadratic = x^2+37*x+9 := by
  norm_num [quadratic,Place.Strip.evaluate]
  ring

lemma root_cases {K : Type} [Field K] [CharP K 71] {x : K} (h : (form K full).eval x=0) :
    x^2+37*x+9=0 ∨ Place.Strip.evaluate x rest=0 := by
  rwa [eval_form,factor,quad_eval,mul_eq_zero] at h

end Mod71
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
