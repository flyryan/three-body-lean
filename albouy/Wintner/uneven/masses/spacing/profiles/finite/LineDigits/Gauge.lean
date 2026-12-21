module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
namespace LineDigits
open Polynomial
noncomputable section
variable {R : Type} [CommRing R]


/-- Integer height allowing a coefficient test at a large positive integer. -/
structure Gauge (R : Type) [CommRing R] where
  wt : R → ℕ
  zero : wt 0 = 0
  one : wt 1 = 1
  plus (x y : R) : wt (x+y) ≤ wt x + wt y
  times (x y : R) : wt (x*y) ≤ wt x * wt y
  neg (x : R) : wt (-x) = wt x
  scalar (n : ℕ) (x : R) : wt (n*x) = n*wt x
  eq_zero (x : R) : wt x=0 → x=0

def integers : Gauge ℤ where
  wt := Int.natAbs
  zero := rfl
  one := rfl
  plus := Int.natAbs_add_le
  times x y := le_of_eq (Int.natAbs_mul x y)
  neg := Int.natAbs_neg
  scalar n x := by simp [Int.natAbs_mul]
  eq_zero x := Int.natAbs_eq_zero.mp

namespace Gauge
variable (v : Gauge R)

def norm (p : R[X]) : ℕ := ∑ i ∈ p.support, v.wt (p.coeff i)

lemma over {p : R[X]} {s : Finset ℕ} (z : p.support ⊆ s) :
    v.norm p=∑ i ∈ s,v.wt (p.coeff i) :=
  Finset.sum_subset z fun _ _ j=>by rw [notMem_support_iff.mp j,v.zero]

lemma norm_zero : v.norm 0 = 0 := by simp [norm]

lemma norm_eq_zero {p : R[X]} (h : v.norm p=0) : p=0 := by
  ext i
  by_cases w : i∈p.support
  · apply v.eq_zero
    have l:=Finset.single_le_sum (s:=p.support)
      (f:=fun i=>v.wt (p.coeff i)) (fun _ _=>Nat.zero_le _) w
    exact Nat.eq_zero_of_le_zero (l.trans (le_of_eq h))
  exact notMem_support_iff.mp w

lemma norm_add (p q : R[X]) : v.norm (p+q) ≤ v.norm p + v.norm q := by
  let s := p.support ∪ q.support
  rw [v.over (show (p+q).support ⊆ s from support_add),
      v.over (show p.support ⊆ s from Finset.subset_union_left),
      v.over (show q.support ⊆ s from Finset.subset_union_right),
      ←Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _=>by rw [coeff_add];exact v.plus _ _

lemma norm_neg (p : R[X]) : v.norm (-p) = v.norm p := by
  simp [norm,v.neg]

lemma norm_scalar (n : ℕ) (p : R[X]) : v.norm (n*p)=n*v.norm p := by
  have e : ((n:R[X])*p).support ⊆ p.support := by
    intro i
    contrapose
    simp only [notMem_support_iff]
    intro h
    rw [←map_natCast (C : R →+* R[X]) n,coeff_C_mul,h,mul_zero]
  rw [v.over e,norm,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _=>by rw [←map_natCast (C : R →+* R[X]) n,coeff_C_mul,v.scalar]

end Gauge

end

end LineDigits
