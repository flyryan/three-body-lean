module

public import ThreeBody.SpaceRarityFrobenius

/-! # Prime periods certified from an integer table -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Place.Strip
open Function
variable {p : ℕ} {L : Type} [Field L] [CharP L p]

def axis : Row := [0,1]

lemma eval_axis (x : L) : evaluate x axis=x := by
  simp [axis,evaluate]

def agrees (p : ℕ) (a b : Row) := check p (plus a (times (-1) b))

lemma agrees_ok {a b : Row} (ok : agrees p a b) (x : L) :
    evaluate x a=evaluate x b := by
  have h := check_ok ok x
  rw [evaluate_plus,evaluate_times,Int.cast_neg,Int.cast_one,neg_one_mul,←sub_eq_add_neg] at h
  exact sub_eq_zero.mp h

/-- In each step multiply the coefficient vector by the table of powers.
No modular polynomial exponentiation is needed during verification. -/
def returnsTo (p : ℕ) (m : Rows) (a : Row) : Rows → Bool
  | [] => agrees p a axis
  | b::l => decide (a.length≤m.length) && agrees p (scaleTable a m) b && returnsTo p m b l

lemma returnsTo_ok {l m : Rows} {a : Row} {x : L} (hp : p.Prime)
    (hw : Powers (p:=p) x 1 m) (ok : returnsTo p m a l) :
    (fun t : L => t^p)^[l.length] (evaluate x a)=x := by
  let : ExpChar L p := ExpChar.prime hp
  induction l generalizing a with
  | nil =>
    rw [returnsTo] at ok
    exact (agrees_ok ok x).trans (eval_axis x)
  | cons b l h =>
    simp only [returnsTo,Bool.and_eq_true,decide_eq_true_eq] at ok
    have ha := agrees_ok ok.1.2 x
    rw [scaleTable_ok _ _ _ _ hw ok.1.1,one_mul,←frobenius_def,←map_evaluate,
      frobenius_def] at ha
    rw [List.length_cons,iterate_succ_apply]
    exact (congrArg ((fun t : L => t^p)^[l.length]) ha).trans (h ok.2)

def separates (p : ℕ) (m z u v : Row) :=
  agrees p (plus (prod u (plus z (times (-1) axis))) (prod v m)) [1]

lemma separates_ok {m z u v : Row} {x : L} (hm : evaluate x m=0) (hz : evaluate x z=x^p)
    (ok : separates p m z u v) : x^p≠x := by
  intro h
  have ha := agrees_ok ok x
  rw [evaluate_plus,evaluate_prod,evaluate_plus,evaluate_times,eval_axis,hz,h,evaluate_prod,
    Int.cast_neg,Int.cast_one,hm,neg_one_mul,add_neg_cancel,mul_zero,mul_zero,add_zero] at ha
  simp [evaluate] at ha

theorem period {m z u v w : Row} {pw dv orb : Rows} {x : L}
    (hp : p.Prime) {n : ℕ} (hn : n.Prime) (hm : evaluate x m=0)
    (hz : same_value p m (liftPower p) z w)
    (hs : separates p m z u v)
    (hpw : multiples p m z [1] pw dv)
    (hret : returnsTo p ([1]::pw) axis orb)
    (hln : orb.length=n) : minimalPeriod (fun t : L => t^p) x=n := by
  have he := (same_value_ok hz hm).symm.trans (liftPower_ok _ p)
  have h₁ : evaluate x [1]=1 := by simp [evaluate]
  have hw := multiples_ok hm he hpw
  rw [h₁] at hw
  have hr := returnsTo_ok hp (x:=x) (m:=[1]::pw) (by rw [Powers]; exact ⟨h₁,hw⟩) hret
  rw [eval_axis,hln] at hr
  have hh : IsPeriodicPt (fun t : L => t^p) n x := hr
  rcases (Nat.dvd_prime hn).mp hh.minimalPeriod_dvd with h|h
  · have hu := isPeriodicPt_minimalPeriod (fun t : L => t^p) x
    rw [h] at hu
    exact (separates_ok hm he hs hu).elim
  exact h

end Place.Strip

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
