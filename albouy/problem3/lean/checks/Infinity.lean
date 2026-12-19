import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-! A rational primitive of W / Q^(3/2) with quadratic Q has an
obstruction when W has degree two. All inputs and the cleared derivative
identity are polynomials over an arbitrary characteristic-zero field. -/

open Polynomial
namespace FreeLine
variable {K : Type*} [Field K]

noncomputable def eu (p : K[X]) := derivative p * X

lemma eu_le (p : K[X]) : (eu p).natDegree ≤ p.natDegree := by
  by_cases h : p.natDegree = 0
  · simp [eu,derivative_of_natDegree_zero h]
  · apply natDegree_mul_le.trans
    rw [natDegree_X]
    exact Nat.succ_le_iff.mpr (natDegree_derivative_lt h)

lemma eu_top (p : K[X]) :
    (eu p).coeff p.natDegree = p.leadingCoeff * (p.natDegree : K) := by
  unfold eu
  rw [← coeff_natDegree]
  cases p.natDegree with
  | zero => simp
  | succ n => rw [coeff_mul_X,coeff_derivative,Nat.cast_succ]

noncomputable def lhs (q p d : K[X]) :=
  C (2:K)*(q*(eu p*d - p*eu d)) - eu q*(p*d)

lemma lhs_le (q p d : K[X]) :
    (lhs q p d).natDegree ≤ q.natDegree + (p.natDegree + d.natDegree) := by
  have pd : (eu p*d-p*eu d).natDegree ≤ p.natDegree+d.natDegree := by
    apply (natDegree_sub_le _ _).trans
    exact max_le (natDegree_mul_le.trans (Nat.add_le_add_right (eu_le p) _))
      (natDegree_mul_le.trans (Nat.add_le_add_left (eu_le d) _))
  unfold lhs
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · exact (natDegree_C_mul_le _ _).trans
      (natDegree_mul_le.trans (Nat.add_le_add_left pd _))
  · exact natDegree_mul_le.trans (Nat.add_le_add (eu_le q) natDegree_mul_le)

lemma lhs_coeff (q p d : K[X]) (hq : q.natDegree = 2) :
    (lhs q p d).coeff (q.natDegree + (p.natDegree + d.natDegree)) =
      2*q.leadingCoeff*p.leadingCoeff*d.leadingCoeff*
          ((p.natDegree : K) - d.natDegree - 1) := by
  have pd : (eu p*d-p*eu d).natDegree ≤ p.natDegree+d.natDegree := by
    apply (natDegree_sub_le _ _).trans
    exact max_le (natDegree_mul_le.trans (Nat.add_le_add_right (eu_le p) _))
      (natDegree_mul_le.trans (Nat.add_le_add_left (eu_le d) _))
  unfold lhs
  rw [coeff_sub, coeff_C_mul, coeff_mul_add_eq_of_natDegree_le le_rfl pd,
    coeff_sub, coeff_mul_add_eq_of_natDegree_le (eu_le p) le_rfl,
    coeff_mul_add_eq_of_natDegree_le le_rfl (eu_le d),
    coeff_mul_add_eq_of_natDegree_le (eu_le q) natDegree_mul_le,
    coeff_mul_degree_add_degree, eu_top, eu_top, eu_top,
    coeff_natDegree, coeff_natDegree, coeff_natDegree, hq]
  push_cast
  ring

/-- For polynomials q,p,d,W with d nonzero, the derivative identity
(p/(d*sqrt(q)))' = W/(q*sqrt(q)) cannot hold if both q and W are
quadratic. The hypothesis is the identity after clearing denominators. -/
theorem no_quadratic_primitive [CharZero K] (q p d W : K[X])
    (hq : q.natDegree = 2) (hd : d ≠ 0)
    (eq : C (2:K)*q*(derivative p*d-p*derivative d) - derivative q*p*d =
      C (2:K)*W*(d*d)) : W.natDegree ≠ 2 := by
  intro hw
  have nw : W ≠ 0 := by intro h; simp [h] at hw
  have nq : q ≠ 0 := by intro h; simp [h] at hq
  have nn : (2:K) ≠ 0 := by norm_num
  have n2 : C (2:K) ≠ 0 := C_ne_zero.mpr nn
  have pr : C (2:K)*W*(d*d) ≠ 0 :=
    mul_ne_zero (mul_ne_zero n2 nw) (mul_ne_zero hd hd)
  have np : p ≠ 0 := by
    intro h
    apply pr
    rw [← eq, h]
    simp
  have hx : lhs q p d = C (2:K)*W*(d*d)*X := by
    unfold lhs eu
    rw [← eq]
    ring
  have nl : lhs q p d ≠ 0 := hx.symm ▸ mul_ne_zero pr X_ne_zero
  have dl : (lhs q p d).natDegree = 2+(d.natDegree+d.natDegree)+1 := by
    rw [hx, natDegree_mul_X pr, natDegree_mul (mul_ne_zero n2 nw)
      (mul_ne_zero hd hd), natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr nn),
      natDegree_mul hd hd,hw]
  have le := lhs_le q p d
  have coef := lhs_coeff q p d hq
  have ge : d.natDegree + 1 ≤ p.natDegree := by omega
  have nz : 2*q.leadingCoeff*p.leadingCoeff*d.leadingCoeff ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero nn (leadingCoeff_ne_zero.mpr nq))
      (leadingCoeff_ne_zero.mpr np)) (leadingCoeff_ne_zero.mpr hd)
  by_cases h : p.natDegree = d.natDegree+1
  · have hh : q.natDegree + (p.natDegree+d.natDegree) = (lhs q p d).natDegree := by omega
    rw [hh, coeff_natDegree, h, Nat.cast_add, Nat.cast_one] at coef
    apply leadingCoeff_ne_zero.mpr nl
    rw [coef]
    ring
  · have lt : (lhs q p d).natDegree < q.natDegree+(p.natDegree+d.natDegree) := by omega
    rw [coeff_eq_zero_of_natDegree_lt lt] at coef
    have zero := (mul_eq_zero.mp coef.symm).resolve_left nz
    apply h
    apply Nat.cast_injective (R := K)
    rw [Nat.cast_add, Nat.cast_one]
    linear_combination zero

#print axioms no_quadratic_primitive
end FreeLine
