module

public import ThreeBody.SpatialGaloisReduce

/-! # A divided difference preserves distinct reductions at simple roots -/
@[expose] public section
noncomputable section
open Polynomial
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
namespace Mod71
open Place.Strip

variable {S K F : Type} [CommRing S] [Field K] [Field F]
variable {ι : S →+* K} {ρ : S →+* F} {x y : K} {u v : F}

/-- Division-free first divided difference. On the diagonal this is the derivative. -/
def cross (x y : K) : Row → K
  | [] => 0
  | _::l => Place.Strip.evaluate x l + y*cross x y l

lemma cross_mul (x y : K) (l : Row) :
    (x-y)*cross x y l = Place.Strip.evaluate x l - Place.Strip.evaluate y l := by
  induction l with
  | nil => simp [cross,Place.Strip.evaluate]
  | cons a l ih =>
    rw [cross,Place.Strip.evaluate,Place.Strip.evaluate]
    linear_combination y*ih

lemma cross_diagonal (x : K) (l : Row) :
    cross x x l = (derivative (form K l)).eval x := by
  induction l with
  | nil => simp [form_nil,cross]
  | cons a l ih =>
    rw [cross,form_cons,derivative_add,derivative_C,derivative_mul,derivative_X,
        zero_add,one_mul,eval_add,eval_form,eval_mul,eval_X,ih]

lemma Reduces.cross_row (h : Reduces ι ρ x u) (g : Reduces ι ρ y v) (l : Row) :
    Reduces ι ρ (cross x y l) (cross u v l) := by
  induction l with
  | nil => exact .zero _ _
  | cons a l ih =>
    rw [cross,cross]
    exact (h.row l).add (g.mul ih)

theorem Reduces.distinct {l : Row} (hi : Function.Injective ι)
    (h : Reduces ι ρ x u) (g : Reduces ι ρ y u)
    (hx : Place.Strip.evaluate x l=0) (hy : Place.Strip.evaluate y l=0)
    (hu : (derivative (form F l)).eval u ≠ 0) : x=y := by
  by_contra he
  have hm := cross_mul x y l
  rw [hx,hy,sub_self] at hm
  have hc := (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr he)
  have ht := h.cross_row g l
  rw [hc,cross_diagonal] at ht
  exact hu (ht.zero_right hi)

end Mod71
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
