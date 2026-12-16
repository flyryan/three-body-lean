module

public import ThreeBody.SpaceRarityJoinResult

/-! # Degree and coefficient bounds for the input lists -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace TestZero
open Polynomial
variable {f g : ℤ[X]} {m n a b j : ℕ}

open Place.Strip

noncomputable def source : Row → ℤ[X]
  | [] => 0
  | i::l => Polynomial.C i + Polynomial.X*source l

lemma source_poly (l : Row) : (source l).map (Int.castRingHom ℚ) = Place.Strip.poly l := by
  induction l with
  | nil => simp [source,Place.Strip.poly]
  | cons i l ih => rw [source,Place.Strip.poly,Polynomial.map_add,Polynomial.map_C,
      Polynomial.map_mul,map_X,ih]; rfl

lemma source_eval (l : Row) (x : ℤ) : (source l).eval x = Place.Strip.evaluate x l := by
  induction l with
  | nil => simp [source,Place.Strip.evaluate]
  | cons i l ih => rw [source,eval_add,eval_C,eval_mul,eval_X,ih,Place.Strip.evaluate,
      Int.cast_id]

lemma source_degree (l : Row) : (source l).natDegree ≤ l.length-1 := by
  rw [←natDegree_map_eq_of_injective
    (show Function.Injective (Int.castRingHom ℚ) from Int.cast_injective) _,source_poly]
  exact Place.Strip.poly_bound l

def low (a : ℕ) (l : Row) := l.all (fun z => decide (z.natAbs≤a))

theorem source_low (l : Row) (hl : low a l=true) : Bound (source l) a := by
  induction l with
  | nil => intro i; simp [source]
  | cons b t ih =>
    simp only [low,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hl
    intro i
    cases i with
    | zero => simpa [source] using hl.1
    | succ i =>
      rw [source,coeff_add,coeff_C,ite_eq_right (by omega),zero_add,coeff_X_mul]
      exact ih hl.2 i

lemma Bound.plus (hf : Bound f a) (hg : Bound g b) : Bound (f+g) (a+b) := by
  intro i
  rw [coeff_add]
  exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (hf i) (hg i))

lemma Bound.neg (hf : Bound f a) : Bound (-f) a := by
  intro i
  simpa using hf i

lemma Bound.times (hf : Bound f a) (hg : Bound g b)
    (hn : f.natDegree≤n) (hm : g.natDegree≤m) :
    Bound (f*g) ((n+m+1)*(a*b)) := by
  intro i
  by_cases hi : n+m < i
  · rw [coeff_eq_zero_of_natDegree_lt
      (natDegree_mul_le.trans (Nat.add_le_add hn hm) |>.trans_lt hi)]
    exact Nat.zero_le _
  rw [coeff_mul]
  apply (Int.natAbs_sum_le _ _).trans
  have hh : (∑ z ∈ Finset.antidiagonal i, (f.coeff z.1*g.coeff z.2).natAbs) ≤
      ∑ _z ∈ Finset.antidiagonal i, a*b := by
    apply Finset.sum_le_sum
    intro z _
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (hf z.1) (hg z.2)
  rw [Finset.sum_const,Finset.Nat.card_antidiagonal,smul_eq_mul] at hh
  exact hh.trans (Nat.mul_le_mul_right _ (by omega))

end TestZero

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
