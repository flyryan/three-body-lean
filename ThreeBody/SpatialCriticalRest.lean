module

public import ThreeBody.SpatialCriticalQuadratic

/-! # The complementary factor cannot contain 400 distinct roots -/
@[expose] public section
noncomputable section
open Polynomial
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
namespace Mod71
open Place.Strip

variable {K : Type} [Field K]

lemma form_bound (l : Row) : (form K l).natDegree≤l.length-1 := by
  induction l with
  | nil => simp [form_nil]
  | cons a l h =>
    rw [form_cons,List.length_cons,Nat.add_sub_cancel]
    apply (natDegree_add_le _ _).trans
    rw [natDegree_C,max_eq_right (Nat.zero_le _)]
    by_cases hz : form K l=0
    · simp [hz]
    rw [natDegree_X_mul hz]
    have hn : l≠[] := fun he => hz (by rw [he,form_nil])
    have : 0<l.length := List.length_pos_of_ne_nil hn
    omega

variable [CharP K 71]

lemma rest_nonzero : form K rest ≠ 0 := by
  have hv : (48:K)≠0 := by
    simpa using mt (CharP.cast_eq_zero_iff K 71 48).mp (by decide)
  intro he
  have h := congrArg (Polynomial.eval (0:K)) he
  rw [eval_form,eval_zero] at h
  change Place.Strip.evaluate (0:K) (48::rest.tail) = 0 at h
  rw [Place.Strip.evaluate,zero_mul,add_zero,Int.cast_ofNat] at h
  exact hv h

set_option maxRecDepth 8192 in
theorem some_moved {ι : Type} [Fintype ι] (a : ι → K) (hi : Function.Injective a)
    (ha : ∀ i, (form K full).eval (a i)=0) (hc : 400≤Fintype.card ι) :
    ∃ i, (fun z : K => z^71)^[393] (a i) ≠ a i := by
  by_contra! h
  apply rest_nonzero (K:=K)
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hi
  · intro i
    rw [eval_form]
    exact (root_cases (ha i)).resolve_left (fun e => moved e (h i))
  exact lt_of_le_of_lt (form_bound rest) ((show rest.length-1<400 by decide +kernel).trans_le hc)

end Mod71
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
