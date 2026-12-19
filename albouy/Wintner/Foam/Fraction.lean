module

public import Foam.Residue

@[expose] public section
noncomputable section
namespace Foam
open Set Filter Topology Polynomial

local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
variable {a b f g w : ps}

/-- Rational germs regular at zero. The denominator need not be a unit. -/
def QuotientGerm (f : ps) := ∃ p q : ℝ[X], p ≠ 0 ∧ (p:ps)*f=q

lemma poly_ne {p : ℝ[X]} (n : p ≠ 0) : (p:ps) ≠ 0 :=
  fun e => n (Polynomial.coe_injective ℝ (e.trans coe_zero.symm))

lemma qpoly (p : ℝ[X]) : QuotientGerm p :=
  ⟨1,p,one_ne_zero, by rw [coe_one,one_mul]⟩

lemma qzero : QuotientGerm 0 := by simpa only [coe_zero] using qpoly 0
lemma qone : QuotientGerm 1 := by simpa only [coe_one] using qpoly 1
lemma qX : QuotientGerm px := by simpa only [coe_X] using qpoly X
lemma qC (c : ℝ) : QuotientGerm (pc c) := by simpa only [coe_C] using qpoly (C c)

namespace QuotientGerm

lemma mul (x : QuotientGerm f) (y : QuotientGerm g) : QuotientGerm (f*g) := by
  obtain ⟨p,q,n,h⟩ := x
  obtain ⟨r,s,m,k⟩ := y
  exact ⟨p*r,q*s,mul_ne_zero n m, by rw [coe_mul,coe_mul,←h,←k];ring⟩

lemma add (x : QuotientGerm f) (y : QuotientGerm g) : QuotientGerm (f+g) := by
  obtain ⟨p,q,n,h⟩ := x
  obtain ⟨r,s,m,k⟩ := y
  exact ⟨p*r,q*r+p*s,mul_ne_zero n m, by rw [coe_mul,coe_add,coe_mul,coe_mul,←h,←k];ring⟩

lemma neg (x : QuotientGerm f) : QuotientGerm (-f) := by
  simpa only [map_neg,map_one,neg_mul,one_mul] using (qC (-1)).mul x

lemma sub (x : QuotientGerm f) (y : QuotientGerm g) : QuotientGerm (f-g) :=
  sub_eq_add_neg f g ▸ x.add y.neg

lemma pull (x : QuotientGerm f) (n : f≠0) (y : QuotientGerm (f*g)) : QuotientGerm g := by
  obtain ⟨p,q,d,h⟩ := x
  obtain ⟨r,s,m,k⟩ := y
  have v : q≠0 := by
    intro e
    rw [e,coe_zero] at h
    exact mul_ne_zero (poly_ne d) n h
  refine ⟨q*r,p*s,mul_ne_zero v m,?_⟩
  rw [coe_mul,coe_mul,←h,←k];ring

lemma derive (x : QuotientGerm f) : QuotientGerm (δ f) := by
  obtain ⟨p,q,d,h⟩ := x
  apply (qpoly p).pull (poly_ne d)
  have a := congrArg δ h
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,PowerSeries.derivative_coe,
    PowerSeries.derivative_coe] at a
  rw [eq_sub_of_add_eq a]
  exact (qpoly _).sub (mul ⟨p,q,d,h⟩ (qpoly _))

end QuotientGerm

end Foam
