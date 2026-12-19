module

public import Foam.Marked
public import Mathlib.RingTheory.Algebraic.Integral

@[expose] public section
noncomputable section
namespace Foam
open Set Filter Topology Polynomial

local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
variable {a b f g w : ps}

lemma base_read (p : ℝ[X]) : (algebraMap ℝ[X] ps p)=(p:ps) := by
  rw [PowerSeries.algebraMap_apply']
  simp

lemma base_integral (p : ℝ[X]) : IsIntegral ℝ[X] (p:ps) := by
  rw [←base_read];exact isIntegral_algebraMap

lemma Atom.clear (u : Atom f) :
    ∃ p : ℝ[X], p≠0 ∧ IsIntegral ℝ[X] ((p:ps)*f) := by
  obtain ⟨p,q,n,k⟩ := u
  refine ⟨p,n,IsIntegral.of_pow (n:=2) (by decide) ?_⟩
  have e : ((p:ps)*f)^2=((p*q:ℝ[X]):ps) := by rw [coe_mul,←k]; ring
  rw [e];exact base_integral _

lemma Stack.clear (u : Stack f) :
    ∃ p : ℝ[X], p≠0 ∧ IsIntegral ℝ[X] ((p:ps)*f) := by
  induction u with
  | nil =>
    refine ⟨1,one_ne_zero,?_⟩
    rw [mul_zero,←coe_zero];exact base_integral _
  | @cons f g a _ r =>
    obtain ⟨p,n,h⟩ := a.clear
    obtain ⟨q,m,k⟩ := r
    refine ⟨p*q,mul_ne_zero n m,?_⟩
    rw [coe_mul,mul_add,mul_comm (p:ps) (q:ps),mul_assoc,mul_comm (q:ps) (p:ps),mul_assoc]
    exact ((base_integral q).mul h).add ((base_integral p).mul k)

lemma Stack.evaluate (u : Stack f) (r : ℝ[X][X]) : Stack (aeval f r) := by
  induction r using Polynomial.induction_on' with
  | add _ _ a b => rw [map_add];exact a.add b
  | monomial n p =>
    rw [aeval_monomial,base_read]
    exact (qpoly _).pack.mul (u.pow n)

lemma Stack.multiplier (u : Stack f) (n : f≠0) :
    ∃ (p : ℝ[X]) (g : ps), p≠0 ∧ Stack g ∧ g*f=(p:ps) := by
  obtain ⟨q,d,k⟩ := u.clear
  obtain ⟨p,e,h⟩ := k.isAlgebraic.exists_coeff_ne_zero_and_aeval_eq_zero
    (mem_nonZeroDivisors_of_ne_zero (mul_ne_zero (poly_ne d) n))
  obtain ⟨r,b⟩ := Polynomial.X_dvd_sub_C (p:=p)
  let z := (q:ps)*f
  have t := congrArg (aeval z) b
  rw [map_sub,h,aeval_C,base_read,map_mul,aeval_X] at t
  refine ⟨p.coeff 0,-((q:ps)*aeval z r),e,
    ((qpoly _).pack.mul (((qpoly q).pack.mul u).evaluate _)).neg,?_⟩
  dsimp only [z] at *
  linear_combination t

end Foam
