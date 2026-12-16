module

public import ThreeBody.SpatialCriticalResidues
public import ThreeBody.SpaceRarityPackModulus

/-! # Integer polynomials and their derivatives in a residue field -/
@[expose] public section
open Polynomial
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
namespace Mod71
open Place.Strip

/-- Interpret a row as a univariate polynomial over any commutative ring. -/
noncomputable def form (S : Type) [CommRing S] (l : Row) : S[X] :=
  Place.Strip.evaluate (Polynomial.X : S[X]) l

variable {S : Type} [CommRing S]

lemma form_nil : form S [] = 0 := rfl

lemma form_cons (a : ℤ) (l : Row) :
    form S (a::l) = Polynomial.C (a:S) + Polynomial.X * form S l := by
  rw [form,Place.Strip.evaluate,map_intCast,form]

lemma eval_form (x : S) (l : Row) : (form S l).eval x=Place.Strip.evaluate x l := by
  induction l with
  | nil => rw [form_nil,eval_zero,Place.Strip.evaluate]
  | cons a l ih =>
    rw [form_cons,eval_add,eval_C,eval_mul,eval_X,ih,Place.Strip.evaluate]

lemma map_form {T : Type} [CommRing T] (φ : S →+* T) (l : Row) :
    (form S l).map φ = form T l := by
  induction l with
  | nil => rw [form_nil,Polynomial.map_zero,form_nil]
  | cons a l ih =>
    rw [form_cons,Polynomial.map_add,map_C,Polynomial.map_mul,map_X,ih,map_intCast,form_cons]

def weighted : ℤ → Row → Row
  | _,[] => []
  | n,a::l => (n*a)::weighted (n+1) l

def slope (l : Row) := weighted 1 l.tail

lemma weighted_form (n : ℤ) (l : Row) :
    form S (weighted n l)=Polynomial.C (n:S)*form S l + Polynomial.X * derivative (form S l) := by
  induction l generalizing n with
  | nil => simp [weighted,form_nil]
  | cons a l ih =>
    rw [weighted,form_cons,ih,form_cons,derivative_add,derivative_C,derivative_mul,
        derivative_X]
    simp only [Int.cast_mul,Int.cast_add,Int.cast_one,map_mul,map_add,map_one]
    ring

lemma slope_form (l : Row) : form S (slope l)=derivative (form S l) := by
  cases l with
  | nil => simp [slope,weighted,form_nil]
  | cons a l =>
    rw [slope,List.tail_cons,weighted_form,form_cons,derivative_add,derivative_C,
      derivative_mul,derivative_X,Int.cast_one,map_one,one_mul,zero_add]

end Mod71
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
