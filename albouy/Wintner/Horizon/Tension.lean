module

public import Horizon.ImpulseRate

@[expose] public section
noncomputable section
namespace Horizon
open Set Filter Topology Polynomial

open Tilt Four
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "dp" => DualNumber ps
open TrivSqZeroExt

open scoped Classical
variable {m : Label → ℝ} {u b : Row Label ℝ} {n x y z : V ℝ}
  {A B : Kernel ℝ} {i j : Label} {g : Profile} {c k : ℝ}

def tension (m : Label → ℝ) (u : Row Label ℝ) (x y : V ℝ) : Kernel ℝ :=
  fun i j => bias m u i j * jump x i j * jump y i j

def piece (m : Label → ℝ) (u : Row Label ℝ) (B : Kernel ℝ) (g : Profile) : Kernel ℝ :=
  fun i j => if chart m u i j=g then B i j else 0

def tune (m : Label → ℝ) (u : Row Label ℝ) (B : Kernel ℝ) (f : Profile → ps) : Kernel ps :=
  fun i j => pc (B i j)*f (chart m u i j)

lemma tune_action (m : Label → ℝ) (u : Row Label ℝ) (B : Kernel ℝ) (x : V ℝ)
    (f : Profile → ps) :
    act (tune m u B f) (constV x)=
      ∑ g∈catalog m u, f g • constV (act (piece m u B g) x) := by
  have d (i : Label) : accel (tune m u B f) (constV x) i =
      ∑ g∈catalog m u, f g * pc (accel (piece m u B g) x i) := by
    simp only [accel,map_sum,Finset.mul_sum]
    rw [Finset.sum_comm (s:=catalog m u)]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_eq_single_of_mem _ (listed m u i j)]
    · simp only [piece,tune,ite_true,cast_jump,map_mul]
      ring
    intro z _ e
    simp [piece,Ne.symm e]
  ext i
  simp only [Finset.sum_apply,act,Pi.smul_apply,smul_eq_mul,constV,
    map_sub,mul_sub,Finset.sum_sub_distrib,d]

lemma tune_det (m : Label → ℝ) (u : Row Label ℝ) (B : Kernel ℝ) (x y : V ℝ) (f : Profile → ps) :
    tri (constV x) (constV y) (act (tune m u B f) (constV y)) =
      ∑ g∈catalog m u, f g * pc (tri x y (act (piece m u B g) y)) := by
  rw [tune_action,cycle,cycle,tri,sum_dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  rw [←const_tri,cycle (constV x),cycle (constV y),tri,smul_dotProduct,smul_eq_mul]

lemma act_sub {R : Type} [CommRing R] (A B : Kernel R) (x : V R) :
    act (A-B) x=act A x-act B x := by
  ext i
  simp only [act,accel,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
  ring

end Horizon
