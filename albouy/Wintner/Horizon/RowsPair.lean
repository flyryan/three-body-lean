module

public import Horizon.Duo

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
variable {m : Label → ℝ} {I : Set ℝ} {q v q' v' : ℝ → Row Label ℝ}
  {u b b' : Row Label ℝ} {n x y : V ℝ}

namespace Duo
variable (d : Duo m I q v q' v' u b b')
include d

lemma pos (i : Label) : PairV (fun t => atScale q t i) (fun t => atScale q' t i)
    (couple (ribbon (u i) (force m u i)) (constV (b i-b' i))) := by
  intro j
  refine ⟨d.first.vector _ _,d.second.vector _ _,(d.transfer i j).1.congr ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t e
  rw [scaled,scaled,←sub_div,mul_div_cancel₀ _ e.ne']

lemma vel (i : Label) :
    PairV (fun t => v t i) (fun t => v' t i) (couple (constV (u i)) 0) :=
  fun j => ⟨d.first.speed _ _,d.second.speed _ _,(d.transfer i j).2⟩

lemma pos_row (x : V ℝ) :
    PairV (fun t => row (atScale q t) x) (fun t => row (atScale q' t) x)
      (couple (ribbon (row u x) (row (force m u) x)) (constV (row b x-row b' x))) := by
  intro i
  refine ⟨d.first.position_row _ i,d.second.position_row _ i,?_⟩
  have k (l : Label) : Leads (fun t => t • (atScale q t l-atScale q' t l)) (constV (b l-b' l)) :=
    fun j => (d.pos l j).variation
  have w := ((k i.succ).offset (k 0)).dot (constant_leads x)
  rw [sub_dotProduct,const_dot,const_dot,←map_sub] at w
  simp only [couple,tangent_part,constV,Pi.sub_apply,row_entry']
  convert w.congr _ using 1
  · congr 1;rw [sub_dotProduct,sub_dotProduct];ring
  filter_upwards with t
  rw [sub_dotProduct,smul_dotProduct,smul_dotProduct,sub_dotProduct,sub_dotProduct]
  simp only [smul_eq_mul]
  ring

lemma vel_row (x : V ℝ) :
    PairV (fun t => row (v t) x) (fun t => row (v' t) x) (couple (constV (row u x)) 0) := by
  intro i
  refine ⟨d.first.velocity_row _ i,d.second.velocity_row _ i,?_⟩
  have k (l : Label) : Leads (fun t => t • (v t l-v' t l)) 0 :=
    fun j => (d.vel l j).variation
  have w := ((k i.succ).offset (k 0)).dot (constant_leads x)
  rw [sub_zero,zero_dotProduct] at w
  refine w.congr ?_
  filter_upwards with t
  rw [sub_dotProduct,smul_dotProduct,smul_dotProduct,sub_dotProduct,sub_dotProduct,
    row_entry',row_entry']
  simp only [smul_eq_mul]
  ring

lemma rise (a : row u n=0) (p : ∀ i,b' i ⬝ᵥ n=b i ⬝ᵥ n) :
    PairV (fun t => row (q t) n) (fun t => row (q' t) n) (couple (constV (row b n)) 0) := by
  have l : row b' n=row b n := by ext i;rw [row_entry',row_entry',p,p]
  have z := d.second.normal_row d.alt a
  rw [l] at z
  intro i
  refine ⟨d.first.normal_row d.base a i,z i,?_⟩
  apply ((d.balance_z a p i.succ).1.cancel (d.balance_z a p 0).1).congr
  filter_upwards with t
  rw [row_entry',row_entry'];ring

lemma fall (a : row u n=0) (p : ∀ i,b' i ⬝ᵥ n=b i ⬝ᵥ n) :
    PairV (fun t => t • row (v t) n) (fun t => t • row (v' t) n) 0 := by
  intro i
  refine ⟨d.first.normal_derivative d.base a i,d.second.normal_derivative d.alt a i,?_⟩
  apply ((d.balance_z a p i.succ).2.cancel (d.balance_z a p 0).2).congr
  filter_upwards with t
  rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,row_entry',row_entry'];ring
end Duo

end Horizon
