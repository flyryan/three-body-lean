module

public import Horizon.TwinSignal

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

lemma couple_zero : couple 0 0=0 := rfl

lemma couple_mul (k : ps) (x y : V ps) :
    couple (k • x) (k • y)=dual k 0 • couple x y := by
  funext i
  apply TrivSqZeroExt.ext <;>
    simp only [couple,Pi.smul_apply,smul_eq_mul,primal,tangent_part,fst_mul,
      DualNumber.snd_mul,zero_mul,add_zero]

lemma couple_constant (k : ps) (x : V ps) :
    couple (k • x) 0=dual k 0 • couple x 0 := by
  rw [←couple_mul,smul_zero]

lemma couple_dot (x a y b : V ps) :
    (couple x a ⬝ᵥ couple y b).snd = x ⬝ᵥ b + a ⬝ᵥ y := by
  simp only [Matrix.vec3_dotProduct,couple,snd_add,DualNumber.snd_mul,primal,tangent_part]
  ring

set_option maxHeartbeats 800000 in
lemma couple_det (x a y b z c : V ps) :
    (tri (couple x a) (couple y b) (couple z c)).snd =
    tri a y z+tri x b z+tri x y c := by
  simp only [tri,Matrix.vec3_dotProduct,cross_apply,Matrix.cons_val,
    couple,snd_add,DualNumber.snd_mul,primal,tangent_part,snd_sub,fst_sub,fst_mul]
  ring

lemma coupled_lift (x : V ps) (i : Label) :
    liftV (couple x 0) i=dual (liftV x i) 0 := by
  cases i using Fin.cases <;> rfl

lemma couple_act (D E : Kernel ps) (x : V ps) :
    act (twinK D E) (couple x 0)=couple (act D x) (act E x) := by
  funext i
  apply TrivSqZeroExt.ext <;>
    simp only [couple,act,accel,jump,coupled_lift,primal,tangent_part,
      fst_sub,snd_sub,fst_sum,snd_sum,fst_mul,DualNumber.snd_mul,twinK,
      sub_self,mul_zero,zero_add]

lemma couple_identity (D E U W : Kernel ps) (x a y : V ps) (s b : ps)
    (w : signal 0 (twinK D U) (twinK E W) (couple x (b • y))
      (couple (s • y) 0) (couple y 0) (couple a 0) (couple y 0) 0=0) :
    4*tri a y (act U y)+tri x y (act W y)=0 := by
  rw [couple_constant,signal_restrict,couple_act,couple_act] at w
  have e := congrArg TrivSqZeroExt.snd w
  simpa only [snd_add,DualNumber.snd_mul,snd_zero,couple_det,tri_mul₁,diag1,
    tri_zero,show ∀ u v : V ps, tri u 0 v=0 by simp [tri],mul_zero,zero_add,
    zero_mul,add_zero,show fst (4:dp)=4 by exact fst_natCast 4,
    show snd (4:dp)=0 by exact snd_natCast 4] using e

end Horizon
