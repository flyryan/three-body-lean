module

public import Horizon.Leading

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

lemma Separate.position_row (s : Separate m I q v u) (x : V ℝ) :
    Leads (fun t => row (atScale q t) x) (ribbon (row u x) (row (force m u) x)) := by
  have a (j : Label) : Leads (fun t => atScale q t j) (ribbon (u j) (force m u j)) := by
    intro i
    simpa only [ribbon,Pi.sub_apply,constV,Pi.smul_apply,smul_eq_mul,mul_comm px] using s.lead j i
  intro i
  have k := ((a i.succ).offset (a 0)).dot (constant_leads x)
  simp only [row_entry,ribbon,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,constV,sub_dotProduct,
    map_sub]
  simp only [ribbon,sub_dotProduct,smul_dotProduct,smul_eq_mul,const_dot] at k
  convert k using 1
  ring

lemma Separate.velocity_row (s : Separate m I q v u) (x : V ℝ) :
    Leads (fun t => row (v t) x) (constV (row u x)) := by
  have a (j : Label) : Leads (fun t => v t j) (constV (u j)) := s.speed j
  intro i
  have k := ((a i.succ).offset (a 0)).dot (constant_leads x)
  rw [sub_dotProduct,const_dot,const_dot] at k
  rw [←map_sub] at k
  simpa only [row_entry',sub_dotProduct,constV] using k

lemma Separate.normal_row (s : Separate m I q v u) (l : Gives m q u b)
    (e : row u n=0) : Leads (fun t => row (q t) n) (constV (row b n)) := by
  have k := s.normal_head l (row_eq.mp e)
  intro i
  have g := (k i.succ).sub (k 0)
  simp only [height,sub_sub_sub_cancel_right,←map_sub] at g
  simpa only [constV,row_entry'] using g

lemma Separate.normal_derivative (s : Separate m I q v u) (l : Gives m q u b)
    (e : row u n=0) : Leads (fun t => t • row (v t) n) 0 := by
  have k := s.normal_speed l (row_eq.mp e)
  intro i
  have g := (k i.succ).sub (k 0)
  simp only [vert,←mul_sub,sub_sub_sub_cancel_right,sub_zero] at g
  simpa only [Pi.zero_apply,Pi.smul_apply,smul_eq_mul,row_entry'] using g

lemma Separate.identity (s : Separate m I q v u) (l : Gives m q u b)
    (e : row u n=0) (h : ∀ᶠ t in atTop, Flat (q t)) (x y : V ℝ) :
    tri (ribbon (row u x) (row (force m u) x)) (ribbon (row u y) (row (force m u) y))
      (constV (row b n))=0 := by
  apply ((s.position_row x).det (s.position_row y) (s.normal_row l e)).zero
  filter_upwards [h] with t k
  have z := k.vanish x y n
  unfold tri at z
  simp only [atScale,row_scale_left,tri,map_smul,LinearMap.smul_apply,smul_dotProduct,
    dotProduct_smul,z,smul_zero]

end Horizon
