module

public import ThreeBody.SpaceSturmResidue

/-! # Evaluation of all rational operations at a root. -/
@[expose] public section
open Set Filter Polynomial SignType
open scoped Topology
namespace ThreeBody.Space.RootSigns

namespace Residue
variable {p : Row} {x : ℝ}

lemma read_many (x : ℝ) (n : ℕ) [n.AtLeastTwo] :
    read x (OfNat.ofNat n : Residue p)=(OfNat.ofNat n : ℝ) := read_num _ _

lemma read_zero (x : ℝ) : read x (0 : Residue p)=0 := by
  rw [read_num,Nat.cast_zero]

lemma read_one (x : ℝ) : read x (1 : Residue p)=1 := by
  rw [read_num,Nat.cast_one]

lemma read_add (x : ℝ) (a b : Residue p) : read x (a+b)=read x a+read x b := by
  change eval x (Row.realize (Row.plus a.coeffs b.coeffs))=_
  rw [Row.plus_ok,eval_add]
  rfl

lemma read_sub (x : ℝ) (a b : Residue p) : read x (a-b)=read x a-read x b := by
  change eval x (Row.realize (Row.minus a.coeffs b.coeffs))=_
  rw [Row.minus_ok,eval_sub]
  rfl

lemma read_neg (x : ℝ) (a : Residue p) : read x (-a)= -read x a := by
  change eval x (Row.realize (Row.times (-1) a.coeffs))=_
  rw [Row.times_ok,eval_mul,eval_C,Rat.cast_neg,Rat.cast_one,neg_one_mul]
  rfl

variable (h : x∈Row.zeros p)
include h

lemma read_mul (a b : Residue p) : read x (a*b)=read x a*read x b :=
  Row.compose_ok h a.coeffs b.coeffs

lemma read_inv (a : Residue p) : read x a⁻¹=(read x a)⁻¹ :=
  Row.reciprocal_ok h a.coeffs

lemma read_div (a b : Residue p) : read x (a/b)=read x a/read x b := by
  change read x (a*b⁻¹)=_
  rw [read_mul h,read_inv h,div_eq_mul_inv]

lemma read_pow (a : Residue p) (n : ℕ) : read x (a^n)=read x a^n := by
  change read x (power a n)=_
  induction n with
  | zero => rw [power,pow_zero,read_one]
  | succ n ih =>
    cases n with
    | zero => rw [power,pow_one]
    | succ n => rw [power,read_mul h,ih,pow_succ _ (n+1)]

end Residue

end ThreeBody.Space.RootSigns
