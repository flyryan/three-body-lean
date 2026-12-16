module

public import ThreeBody.SpaceRarityTangent

/-! # Reusable tables of powers in residue fields -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Place.Strip

variable {p : ℕ} {L : Type} [Field L] [CharP L p]

/-- At a root of m, the first row is congruent to the second. -/
def same_value (p : ℕ) (m u v h : Row) :=
  check p (plus (plus u (times (-1) v)) (times (-1) (prod h m)))

lemma same_value_ok {m u v h : Row} (ok : same_value p m u v h) {x : L}
    (hm : evaluate x m=0) : evaluate x u=evaluate x v := by
  have he := check_ok ok x
  rw [evaluate_plus,evaluate_plus,evaluate_times,evaluate_times,evaluate_prod,
    hm,mul_zero,mul_zero,add_zero,Int.cast_neg,Int.cast_one,neg_one_mul] at he
  exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact he)

def liftPower (p : ℕ) : Row := (List.replicate p 0)++[1]

lemma liftPower_ok (x : L) (k : ℕ) : evaluate x (liftPower k)=x^k := by
  unfold liftPower
  induction k with
  | zero => simp [evaluate]
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append,evaluate,Int.cast_zero,zero_add,ih,pow_succ']

/-- Entries aᵢ of a shared table satisfy aᵢ(x) = (x^p)^i for x a root of m. -/
def Powers {p : ℕ} (x v : L) : Rows → Prop
  | [] => True
  | a::l => evaluate x a=v ∧ Powers (p:=p) x (v*x^p) l

/-- Successive table entries are multiplied by the same reduced x^p. -/
def multiples (p : ℕ) (m z a : Row) : Rows → Rows → Bool
  | [],_ => true
  | _::_,[] => false
  | b::l,h::u => same_value p m (prod a z) b h && multiples p m z b l u

lemma multiples_ok {m z a : Row} {x : L}
    (hm : evaluate x m=0) (hz : evaluate x z=x^p)
    {l u : Rows} (ok : multiples p m z a l u) :
    Powers (p:=p) x (evaluate x a*x^p) l := by
  induction l generalizing a u with
  | nil => exact True.intro
  | cons b l ih =>
    cases u with
    | nil => simp [multiples] at ok
    | cons h u =>
      simp only [multiples,Bool.and_eq_true] at ok
      have he := (same_value_ok ok.1 hm).symm
      rw [evaluate_prod,hz] at he
      rw [Powers,←he]
      exact ⟨rfl,ih ok.2⟩

def scaleTable : Row → Rows → Row
  | [],_ => []
  | _::_,[] => []
  | a::l,b::m => plus (times a b) (scaleTable l m)

omit [CharP L p] in
lemma scaleTable_ok (x v : L) (l : Row) (u : Rows)
    (hw : Powers (p:=p) x v u) (hl : l.length≤u.length) :
    evaluate x (scaleTable l u)=v*evaluate (x^p) l := by
  induction l generalizing u v with
  | nil => rw [scaleTable,evaluate,evaluate,mul_zero]
  | cons a l ih =>
    cases u with
    | nil => simp at hl
    | cons b u =>
      rw [Powers] at hw
      simp only [List.length_cons,Nat.succ_le_succ_iff] at hl
      rw [scaleTable,evaluate_plus,evaluate_times,hw.1,ih _ _ hw.2 hl,evaluate]
      ring

end Place.Strip

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
