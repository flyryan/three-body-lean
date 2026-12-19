module

public import Horizon.Weighted

@[expose] public section
noncomputable section
namespace Horizon
open Set Filter Topology Polynomial

open Tilt Four
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {m : Label → ℝ} {I : Set ℝ} {q v : ℝ → Row Label ℝ}
  {u b : Row Label ℝ} {n x y : V ℝ}

abbrev Kernel (R : Type) := Label → Label → R

section
variable {R : Type} [CommRing R] (D : Kernel R) (X Y : V R) (s : R)
def liftV (x : V R) (i : Label) : R := Fin.cases (motive:=fun _ => R) 0 x i
def jump (x : V R) (i j : Label) := liftV x j-liftV x i
def accel (d : Kernel R) (x : V R) (i : Label) := ∑ j, d i j * jump x i j
def act (d : Kernel R) (x : V R) : V R := fun i => accel d x i.succ-accel d x 0

@[simp] lemma act_nil : act D 0 = 0 := by
  have h (i : Label) : liftV (0:V R) i=0 := by cases i using Fin.cases <;> rfl
  ext i
  simp [act,accel,jump,h]
lemma act_scale : act D (s • X)=s • act D X := by
  have h (i : Label) : liftV (s • X) i=s*liftV X i := by
    cases i using Fin.cases
    · change 0=s*0;ring
    · rfl
  ext i
  simp only [act,accel,jump,h,Pi.smul_apply,smul_eq_mul,←mul_sub,mul_left_comm _ s,
    ←Finset.mul_sum]
lemma act_add : act D (X+Y)=act D X+act D Y := by
  have h (i : Label) : liftV (X+Y) i=liftV X i+liftV Y i := by
    cases i using Fin.cases
    · change (0:R)=0+0;ring
    · rfl
  ext i
  simp only [act,accel,jump,h,Pi.add_apply,add_sub_add_comm (liftV X _) (liftV Y _)
    (liftV X _) (liftV Y _),mul_add,Finset.sum_add_distrib]
  ring

lemma act_kernel : act (s • D) X=s • act D X := by
  ext i
  simp only [act,accel,Pi.smul_apply,smul_eq_mul,mul_assoc,←Finset.mul_sum,←mul_sub]

end

lemma lift_row (u : Row Label ℝ) (x : V ℝ) (i : Label) :
    liftV (row u x) i=(u i-u 0) ⬝ᵥ x := by
  cases i using Fin.cases
  · rw [sub_self,zero_dotProduct];rfl
  · rfl

lemma jump_row (u : Row Label ℝ) (x : V ℝ) (i j : Label) :
    jump (row u x) i j=(u j-u i) ⬝ᵥ x := by
  simp [jump,lift_row,sub_dotProduct]

def grav (m : Label → ℝ) (q : Row Label ℝ) : Kernel ℝ :=
  fun i j => m j * (len (q j-q i))⁻¹^3
def rate (m : Label → ℝ) (q v : Row Label ℝ) : Kernel ℝ :=
  fun i j => -3*m j*((v j-v i) ⬝ᵥ (q j-q i)) * (len (q j-q i))⁻¹^5

lemma applied (m : Label → ℝ) (u : Row Label ℝ) (x : V ℝ) :
    act (grav m u) (row u x)=row (force m u) x := by
  ext i
  simp only [act,accel,grav,jump_row,row_entry',force,sum_dotProduct,
    smul_dotProduct,smul_eq_mul]

end Horizon
