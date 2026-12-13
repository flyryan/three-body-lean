module

public import ThreeBody.SpaceInterpolation

/-! # A shared array of integer coefficients for exact interpolation -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open Polynomial

/-- Keep just degrees zero through n+1 of the product of X-i for i < k.
Each pass reads only the previous frozen row. -/
def weightRow (n : ℕ) : ℕ → Array ℤ
  | 0 => Array.ofFn (fun t : Fin (n+2) => if t.val = 0 then (1:ℤ) else 0)
  | k+1 =>
    let prev := weightRow n k
    Array.ofFn fun t : Fin (n+2) =>
      (if t.val = 0 then 0 else prev.getD (t.val-1) 0) - prev.getD t.val 0 * k

lemma weight_getD {α : Type*} {N : ℕ} {f : Fin N → α} (i : ℕ) (hi : i < N) (x : α) :
    (Array.ofFn f).getD i x = f ⟨i,hi⟩ := by
  simp [Array.getD_eq_getD_getElem?,hi]

noncomputable def weightProd (k : ℕ) : ℚ[X] :=
  ∏ i ∈ Finset.range k, (Polynomial.X - C (i:ℚ))

theorem weightRow_eq (n k i : ℕ) (hi : i < n+2) :
    ((weightRow n k).getD i 0 : ℚ) = (weightProd k).coeff i := by
  induction k generalizing i with
  | zero =>
    rw [weightRow,weight_getD _ hi]
    simp [weightProd,coeff_one]
  | succ k ih =>
    rw [weightRow,weight_getD _ hi]
    have hs : weightProd (k+1) = weightProd k * (Polynomial.X - C (k:ℚ)) :=
      Finset.prod_range_succ _ _
    rw [hs]
    cases i with
    | zero =>
      simp only [ite_true,Int.cast_sub,Int.cast_zero,Int.cast_mul,Int.cast_natCast,
        ih 0 (by omega),mul_sub,coeff_sub,coeff_mul_X_zero,coeff_mul_C]
    | succ i =>
      simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,Int.cast_sub,Int.cast_mul,
        Int.cast_natCast,ih i (by omega),ih (i+1) hi,coeff_mul_X_sub_C]

end ThreeBody.Space
