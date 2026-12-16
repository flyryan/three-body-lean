module

public import ThreeBody.SpatialGaloisReduce
public import ThreeBody.SpatialCriticalBezout

/-! # The leading coefficient remains a unit and roots admit reductions -/
@[expose] public section
noncomputable section
open Polynomial
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
namespace Mod71
open Place.Strip

variable {l : Row} {F : Type} [Field F] [CharP F 71]

lemma form_rat (l : Row) : form ℚ l=Place.Strip.poly l := by
  induction l with
  | nil => rfl
  | cons a l h => rw [form_cons,h,Place.Strip.poly]

lemma eval_rat {K : Type} [Field K] [Algebra ℚ K] (x : K) (l : Row) :
    aeval x (Place.Strip.poly l) = Place.Strip.evaluate x l := by
  rw [←form_rat,aeval_def,eval₂_eq_eval_map,map_form,eval_form]

lemma form_mod (hl : l.map (fun z => z%71)=full) : form F l = form F full := by
  rw [←hl]
  clear hl
  induction l with
  | nil => rfl
  | cons a l h =>
    rw [List.map_cons,form_cons,form_cons]
    have ht := congrArg (fun z : ℤ => (z:F)) (Int.emod_add_mul_ediv a 71)
    simp only [Int.cast_add,Int.cast_mul,Int.cast_ofNat,
      (show (71:F)=0 by simpa using CharP.cast_eq_zero F 71),zero_mul,add_zero] at ht
    rw [ht,h]

omit [CharP F 71] in
lemma form_get (l : Row) (n : ℕ) :
    (form F l).coeff n = ((l.drop n).headD 0 : ℤ) := by
  induction l generalizing n with
  | nil => simp [form_nil]
  | cons a l h =>
    rw [form_cons,coeff_add]
    cases n with
    | zero => simp
    | succ n =>
      rw [coeff_X_mul,coeff_C,ite_eq_right (by omega),zero_add,h,List.drop_succ_cons]

set_option maxRecDepth 8192 in
lemma lead_unit (hl : l.map (fun z => z%71)=full) (hd : (Place.Strip.poly l).natDegree=401) :
    ((form ℤ l).leadingCoeff:F) ≠ 0 := by
  have hh := natDegree_map_eq_of_injective (f:=Int.castRingHom ℚ) Int.cast_injective (form ℤ l)
  rw [map_form,form_rat,hd] at hh
  rw [←coeff_natDegree,←hh]
  change Int.castRingHom F ((form ℤ l).coeff 401)≠0
  rw [←coeff_map,map_form,form_mod hl,form_get,show (full.drop 401).headD 0=12 by decide +kernel]
  exact mt (CharP.intCast_eq_zero_iff F 71 12).mp (by decide)

end Mod71
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
