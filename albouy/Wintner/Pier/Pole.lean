module

public import Pier.Complex

@[expose] public section
noncomputable section
namespace Pier
open Set Filter Topology Polynomial

local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
open Horizon Foam
open scoped Classical
variable {g : Profile} {a k : ℝ} {F G H R B U V : ps}

lemma poles (n : ℕ) (s : Finset Profile) (f : Profile → ps) :
    D n (∑ i∈s,f i)=∑ i∈s,D n (f i) := by
  ext i
  simp only [D_coeff,map_sum,Finset.mul_sum]

lemma limit (s : Finset Profile) (p l b : Profile → ℝ) (β a : ℝ)
    (ok : ∀ j∈s, BranchOK j)
    (h : g∈s) (w : mixed g) (hp : 0<p g) (hl : 0<l g)
    (e : G = pc β * ∑ j∈s,first a (p j) j)
    (u : H = pc β * ∑ j∈s,second a (l j) (b j) j)
    (c : D 4 G = D 1 H-px*pc a*D 5 H) : β=0 := by
  by_contra r
  have r₀ : pc β≠0 := (map_ne_zero_iff _ PowerSeries.C_injective).mpr r
  apply detectable w a _ _ _ hp hl
  refine Wake.isolate_odd s (fun j => mark a (p j) (l j) (b j) j) 4 ok ?_ h w
  have d : tick (pc β)=0 := by simp [tick]
  rw [e,u,only _ _ _ d,only _ _ _ d,only _ _ _ d,
    mul_left_comm (px*pc a),←mul_sub] at c
  replace c := mul_left_cancel₀ r₀ c
  rw [poles,poles,poles,Finset.mul_sum,←Finset.sum_sub_distrib] at c
  replace c := sub_eq_zero.mpr c
  rw [←Finset.sum_sub_distrib] at c
  refine Eq.trans (Finset.sum_congr rfl ?_) c
  exact fun j h => mark_ps (ok j h) _ _ _ _

end Pier
