module

public import ThreeBody.SpaceWeightRow

/-! # Synthetic division of the truncated integer product at an interpolation node -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open Polynomial

/-- The pair is the prefix evaluated at j and the next power of j.
The polynomial is never evaluated at an inexact real argument. -/
def weightPrefix (row : Array ℤ) (j : ℕ) : ℕ → ℤ × ℤ
  | 0 => (row.getD 0 0,j)
  | k+1 =>
    let p := weightPrefix row j k
    (p.1 + row.getD (k+1) 0 * p.2, p.2 * j)

lemma weightPrefix_power (row : Array ℤ) (j k : ℕ) :
    (weightPrefix row j k).2 = (j:ℤ)^(k+1) := by
  induction k with
  | zero => simp [weightPrefix]
  | succ k ih => rw [weightPrefix,pow_succ _ (k+1),← ih]

lemma weightPrefix_identity {n m j : ℕ} {q : ℚ[X]}
    (h : weightProd m = q * (Polynomial.X - C (j:ℚ))) (k : ℕ) (hk : k ≤ n) :
    ((weightPrefix (weightRow n m) j k).1:ℚ) =
      -(q.coeff k) * ((weightPrefix (weightRow n m) j k).2:ℚ) := by
  induction k with
  | zero =>
    simp only [weightPrefix,weightRow_eq n m 0 (by omega),h,mul_sub,
      coeff_sub,coeff_mul_X_zero,coeff_mul_C,Int.cast_natCast]
    ring
  | succ k ih =>
    simp only [weightPrefix,Int.cast_add,Int.cast_mul,Int.cast_natCast,
      weightRow_eq n m (k+1) (by omega),ih (by omega),h,coeff_mul_X_sub_C]
    ring

/-- Extract degree n of the polynomial after deleting the factor X-j,
or of the entire product if j is not a node. The case j=0 is a shift. -/
def weightNumerator (row : Array ℤ) (n m j : ℕ) : ℚ :=
  if j < m then
    if j = 0 then (row.getD (n+1) 0:ℚ)
    else
      let z := weightPrefix row j n
      (-(z.1:ℚ)) / (z.2:ℚ)
  else (row.getD n 0:ℚ)

theorem weightNumerator_eq (n m j : ℕ) :
    weightNumerator (weightRow n m) n m j =
      (∏ i ∈ (Finset.range m).erase j, (Polynomial.X - C (i:ℚ))).coeff n := by
  unfold weightNumerator
  split
  next hj =>
    let q : ℚ[X] := ∏ i ∈ (Finset.range m).erase j, (Polynomial.X - C (i:ℚ))
    have hf : weightProd m = q * (Polynomial.X - C (j:ℚ)) :=
      (Finset.prod_erase_mul (Finset.range m) (fun i => Polynomial.X - C (i:ℚ))
        (Finset.mem_range.mpr hj)).symm
    split
    next hjz =>
      rw [weightRow_eq n m (n+1) (by omega),hf,coeff_mul_X_sub_C,hjz]
      simp [q,hjz]
    next hjz =>
      have hn : ((weightPrefix (weightRow n m) j n).2:ℚ) ≠ 0 := by
        rw [weightPrefix_power]
        exact_mod_cast pow_ne_zero _ hjz
      exact (div_eq_iff hn).mpr (by rw [weightPrefix_identity hf n le_rfl,neg_mul,neg_neg])
  next hj =>
    rw [Finset.erase_eq_of_notMem (by simpa using hj : j ∉ Finset.range m),
      weightRow_eq n m n (by omega)]
    rfl

end ThreeBody.Space
