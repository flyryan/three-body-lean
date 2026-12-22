module

public import LineApex.Value

@[expose] public section
namespace LineApex
noncomputable section
open scoped Matrix Classical
open LineJet LineJet.Expr Finset

open LineRibbon (put)

structure Cubic (R : Type) where
  c00 : R
  c01 : R
  c02 : R
  c10 : R
  c11 : R
  c12 : R
  c20 : R
  c21 : R
  c30 : R

def Cubic.eval {R : Type} [CommRing R] (c : Cubic R) (a r w : R) :=
  c.c00 * r^0 * a^3 * w^0 +
  c.c01 * r^0 * a^2 * w^1 +
  c.c02 * r^0 * a^1 * w^2 +
  c.c10 * r^1 * a^2 * w^0 +
  c.c11 * r^1 * a^1 * w^1 +
  c.c12 * r^1 * a^0 * w^2 +
  c.c20 * r^2 * a^1 * w^0 +
  c.c21 * r^2 * a^0 * w^1 +
  c.c30 * r^3 * a^0 * w^0

def eleven {R : Type} [CommRing R] (f : ℕ→R) : Cubic R :=
  ⟨put f t00, put f t01, put f t02, put f t10, put f t11, put f t12, put f t20, put f t21, put f t30⟩

theorem use11 {s : Data} {x : Positions} (e : Entry s) (w : Law s x)
    (a : s.a≠0) (b : s.wide≠0) :
    (eleven (readings s)).eval (s.a^2) s.wide s.high=0 := by
  obtain ⟨ok,exactly⟩:=Bool.and_eq_true _ _ |>.mp certificate
  have z : val (edge (assign s) 0 0) formula=0 := by
    rw [←eq_of_test _ _ _ exactly,eval_mul,volume_zero (Entry.rows e) w ok,mul_zero]
  rw [formula,eval_mul,eval_mul,clock,transverse] at z
  have h:=(mul_eq_zero.mp z).resolve_left (mul_ne_zero a b)
  simp only [eval_add,eval_mul,eval_pow,clock,axial,
    evaluate s good00,
    evaluate s good01,
    evaluate s good02,
    evaluate s good10,
    evaluate s good11,
    evaluate s good12,
    evaluate s good20,
    evaluate s good21,
    evaluate s good30] at h
  simp only [eleven,Cubic.eval]
  linear_combination h

end

end LineApex
