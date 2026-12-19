module

public import Horizon.Triple

@[expose] public section
noncomputable section
namespace Horizon
open Set Filter Topology Polynomial

open Tilt Four
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))

variable {u v w z : V ℝ}

set_option maxHeartbeats 1100000 in
lemma cram (u v w z : V ℝ) :
    tri u v w • z=tri z v w • u+tri u z w • v+tri u v z • w := by
  funext i
  fin_cases i <;>
    simp only [tri,Matrix.vec3_dotProduct,cross_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul,
      Matrix.cons_val, Fin.reduceFinMk] <;>
    ring

lemma in_span (a : tri u v w≠0) (b : tri u v z=0) :
    ∃ c d : ℝ, z=c • u+d • v := by
  refine ⟨(tri u v w)⁻¹ * tri z v w,(tri u v w)⁻¹ * tri u z w,?_⟩
  have k := cram u v w z
  rw [b,zero_smul,add_zero] at k
  rw [mul_smul,mul_smul,←smul_add,←k,smul_smul,inv_mul_cancel₀ a,one_smul]

lemma in_line (a : tri u v w≠0) (b : tri u v z=0) (c : tri w v z=0) :
    ∃ d : ℝ, z=d • v := by
  obtain ⟨r,s,e⟩ := in_span a b
  have h : tri w v u≠0 := by rw [cycle,anti];exact neg_ne_zero.mpr (by rwa [cycle u v] at a)
  rw [e,tri_add₃,tri_mul₃,tri_mul₃,diag3,mul_zero,add_zero] at c
  rw [(mul_eq_zero.mp c).resolve_right h,zero_smul,zero_add] at e
  exact ⟨s,e⟩

lemma first_independent {k : V ℝ} (a : tri u v w≠0) (b : tri u v z=0)
    (d : tri w v z+tri u k z=0) (e : z≠0) : tri u z w≠0 := by
  intro h
  have y : tri v u z=0 := by rw [anti1,b,neg_zero]
  have m : tri v u w≠0 := by rw [anti1];exact neg_ne_zero.mpr a
  have r : tri w u z=0 := by rw [cycle,h]
  obtain ⟨s,q⟩ := in_line m y r
  rw [q,tri_mul₃,tri_mul₃,diag2,mul_zero,add_zero] at d
  have j : tri w v u≠0 := by rw [cycle,anti];exact neg_ne_zero.mpr (by rwa [cycle u v] at a)
  rw [(mul_eq_zero.mp d).resolve_right j,zero_smul] at q
  exact e q

end Horizon
