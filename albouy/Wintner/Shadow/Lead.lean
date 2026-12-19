module

public import Shadow.Edges

@[expose] public section
noncomputable section
namespace Shadow
open Set Filter Topology Polynomial

open Four
open Tilt hiding pairs
open Horizon hiding angle interaction predicted inferred chart pairs Duo bias pivot lever surge surgeRate
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r s : ℝ} {i j : ι}
variable {L : Grid ι} {W : Row ι ℝ} {Z : ι → ℝ} {a b₁ c : ℝ} {k : ℝ}

open Sail

local notation "dp" => DualNumber ps
open TrivSqZeroExt
variable {q' v' : ℝ → Row ι ℝ} {b' : Row ι ℝ} {n : V ℝ}

namespace Duo
variable (d : Duo m I q v q' v' u b b')
include d

lemma pose (x : V ℝ) (i : ι) :
    Twin (fun t=>angle (atScale q t) x i) (fun t=>angle (atScale q' t) x i)
      (dual (shifted m u x i) (pc (angle (b-b') x i))) := by
  refine ⟨first_column d.first x i,first_column d.second x i,?_⟩
  have l : Leads (fun t=>t • (atScale q t i-atScale q' t i)) (constV (b i-b' i)) :=
    fun j=>(d.pos i j).variation
  simpa only [primal,tangent_part,col,angle,Pi.sub_apply,smul_dotProduct,sub_dotProduct,smul_eq_mul,const_dot,
    map_sub] using l.dot (constant_leads x)

lemma motion (x : V ℝ) (i : ι) :
    Twin (fun t=>angle (v t) x i) (fun t=>angle (v' t) x i)
      (dual (col (angle u x) i) 0) := by
  refine ⟨second_column d.first x i,second_column d.second x i,?_⟩
  have l : Leads (fun t=>t • (v t i-v' t i)) 0 :=
    fun j=>(d.vel i j).variation
  simpa only [primal,tangent_part,col,angle,Pi.sub_apply,smul_dotProduct,sub_dotProduct,smul_eq_mul,
    zero_dotProduct] using l.dot (constant_leads x)

lemma rise (e : ∀ i,u i ⬝ᵥ z=r) (p : ∀ i,b' i ⬝ᵥ z=b i ⬝ᵥ z) (i : ι) :
    Twin (height q z r i) (height q' z r i) (dual (col (angle b z) i) 0) := by
  refine ⟨d.first.normal_head d.base e i,?_,?_⟩
  · simpa only [primal,tangent_part,col,angle,p] using d.second.normal_head d.alt e i
  simpa only [primal,tangent_part,col,angle,height,sub_sub_sub_cancel_right] using (d.balance_z e p i).1

lemma fall (e : ∀ i,u i ⬝ᵥ z=r) (p : ∀ i,b' i ⬝ᵥ z=b i ⬝ᵥ z) (i : ι) :
    Twin (fun t=>t*vert v z r i t) (fun t=>t*vert v' z r i t) (0:dp) := by
  refine ⟨d.first.normal_speed d.base e i,d.second.normal_speed d.alt e i,?_⟩
  refine (d.balance_z e p i).2.congr ?_
  filter_upwards with t
  rw [vert,vert];ring

end Duo

end Shadow
