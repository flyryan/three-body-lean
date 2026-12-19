module

public import Tilt.Hull
public import Mathlib.RingTheory.Valuation.LocalSubring

/-! A varying scalar can be made unbounded at a valuation trivial on all
differential constants. No finite generation or analytic continuation is needed. -/
@[expose] public section
noncomputable section
namespace Four
open Polynomial
variable {F : Type} [Field F] (D : Derivation ℤ F F)

def still : Subfield F where
  carrier := {x | D x = 0}
  zero_mem' := map_zero D
  one_mem' := D.map_one_eq_zero
  add_mem' := fun {_ _} a b => by simp only [Set.mem_ofPred_eq] at *; rw [map_add,a,b,zero_add]
  neg_mem' := fun {_} a => by simp only [Set.mem_ofPred_eq] at *; rw [map_neg,a,neg_zero]
  mul_mem' := fun {_ _} a b => by simp only [Set.mem_ofPred_eq] at *; rw [D.leibniz,a,b,smul_zero,smul_zero,add_zero]
  inv_mem' := fun {_} a => by simp only [Set.mem_ofPred_eq] at *; rw [D.leibniz_inv,a,smul_zero]

theorem still_iff {x : F} : x ∈ still D ↔ D x = 0 := Iff.rfl

theorem chain (x : F) (p : (still D)[X]) :
    D (aeval x p) = aeval x (derivative p) * D x := by
  induction p using Polynomial.induction_on with
  | C u => rw [aeval_C,derivative_C,map_zero,zero_mul]; exact u.property
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add,map_add,add_mul]
  | monomial n u ih =>
    rw [pow_succ,←mul_assoc]
    generalize C u * X ^ n = p at *
    rw [map_mul,aeval_X,D.leibniz,smul_eq_mul,smul_eq_mul,ih,derivative_mul,
      derivative_X,mul_one,map_add,map_mul,aeval_X]
    ring

variable [CharZero F]

theorem closed : IsIntegrallyClosedIn (still D).toSubring F := by
  apply Subring.isIntegrallyClosedIn_iff.mpr
  intro x hx
  have h : IsIntegral (still D) x := hx
  have e := minpoly.aeval (still D) x
  have ne := (minpoly.irreducible h).separable.aeval_derivative_ne_zero e
  have a := chain D x (minpoly (still D) x)
  rw [e,map_zero] at a
  exact (mul_eq_zero.mp a.symm).resolve_left ne

theorem unbounded {x : F} (h : D x ≠ 0) :
    ∃ V : ValuationSubring F, (still D).toSubring ≤ V.toSubring ∧ x ∉ V :=
  have := closed D
  Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (R := (still D).toSubring) h
end Four
