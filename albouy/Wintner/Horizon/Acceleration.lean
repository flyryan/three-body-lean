module

public import Horizon.Operator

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

variable {t : ℝ}

lemma gravity_d (run : Four.Physical m I q v) (e : t∈I) (i j : Label) :
    HasDerivAt (fun s => grav m (q s) i j) (rate m (q t) (v t) i j) t := by
  by_cases h : j=i
  · subst j
    simp only [grav,rate,sub_self,zero_dotProduct,mul_zero,zero_mul]
    exact hasDerivAt_const _ _
  have w := sub_ne_zero.mpr (run.apart _ e j i h)
  have d := (hasDerivAt_pi.mp (run.first _ e) j).fun_sub (hasDerivAt_pi.mp (run.first _ e) i)
  have hsq := (both_d d d).sqrt (dot_pos w).ne'
  have hp := (len_pos w).ne'
  simp only [len,root_real] at hp
  have s := (((hsq.fun_inv hp).fun_pow 3).const_mul (m j))
  simp only [grav,rate,len,root_real]
  convert s using 1
  rw [dotProduct_comm (q t j-q t i) (v t j-v t i)]
  norm_num
  field_simp
  ring

def jerk (m : Label → ℝ) (u v : Row Label ℝ) (x : V ℝ) :=
  act (grav m u) (row v x) + act (rate m u v) (row u x)

lemma jerk_d (run : Four.Physical m I q v) (e : t∈I) (x : V ℝ) :
    HasDerivAt (fun s => row (force m (q s)) x) (jerk m (q t) (v t) x) t := by
  have each (i j : Label) :
      HasDerivAt (fun s => grav m (q s) i j * jump (row (q s) x) i j)
        (rate m (q t) (v t) i j * jump (row (q t) x) i j +
          grav m (q t) i j * jump (row (v t) x) i j) t := by
    simp only [jump_row]
    exact (gravity_d run e i j).mul (Four.dot_deriv
      ((hasDerivAt_pi.mp (run.first _ e) j).sub (hasDerivAt_pi.mp (run.first _ e) i)) x)
  have agg (i : Label) :
      HasDerivAt (fun s => accel (grav m (q s)) (row (q s) x) i)
        (accel (rate m (q t) (v t)) (row (q t) x) i + accel (grav m (q t)) (row (v t) x) i) t := by
    simp only [accel,←Finset.sum_add_distrib]
    apply HasDerivAt.fun_sum
    exact fun j _ => each i j
  simp only [←applied]
  apply hasDerivAt_pi.mpr
  intro i
  convert (agg i.succ).fun_sub (agg 0) using 1
  · rfl
  simp only [jerk,act,Pi.add_apply]
  ring

end Horizon
