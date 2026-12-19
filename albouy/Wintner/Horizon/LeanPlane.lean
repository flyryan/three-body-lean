module

public import Horizon.RowsPair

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

lemma flat_tri (h : ∀ᶠ t in atTop,Flat (q t)) (x y n : V ℝ) : ∀ᶠ t in atTop,
    tri (row (atScale q t) x) (row (atScale q t) y) (row (q t) n)=0 := by
  filter_upwards [h] with t f
  rw [atScale,row_scale_left,row_scale_left,tri_mul₁,tri_mul₂,f.vanish,mul_zero,mul_zero]

lemma ribbon_multiple (y : V ℝ) (k : ℝ) :
    ribbon y (k • y)=(1-px*pc k) • constV y := by
  rw [ribbon,constV_scale,smul_smul,sub_smul,one_smul]

namespace Duo
variable (d : Duo m I q v q' v' u b b')
include d

lemma position_constraint (a : row u n=0) (p : ∀ i,b' i ⬝ᵥ n=b i ⬝ᵥ n)
    {k : ℝ} (j : row b n=row u y) (z : row (force m u) y=k • row u y)
    (w : tri (row u x) (row u y) (row (force m u) x)≠0) :
    ∃ c : ℝ,row b y-row b' y=c • row u y := by
  have r := ((d.pos_row x).det (d.pos_row y) (d.rise a p)).zero
    (flat_tri d.flat x y n) (flat_tri d.flat' x y n)
  have t := congrArg snd r
  rw [couple_det,snd_zero,j,z,ribbon_multiple,tri_mul₂,diag3,mul_zero,zero_add,
    show ∀ w v : V ps,tri w v 0=0 by simp [tri],add_zero,anti,neg_eq_zero,ribbon,
    tri_sub₁,tri_mul₁,const_tri,const_tri] at t
  obtain ⟨h,f⟩ := strip t
  exact in_line w h (PowerSeries.C_injective (f.trans (map_zero _).symm))

lemma force_constraint (a : row u n=0) (p : ∀ i,b' i ⬝ᵥ n=b i ⬝ᵥ n)
    {k r : ℝ} (j : row b n=row u y) (z : row (force m u) y=k • row u y)
    (w : row b y-row b' y=0) (v₀ : row b x-row b' x=r • row u y)
    {D E U W : Kernel ps}
    (kd : PairK (fun t=>grav m (atScale q t)) (fun t=>grav m (atScale q' t)) (twinK D U))
    (ke : PairK (fun t=>rate m (atScale q t) (v t)) (fun t=>rate m (atScale q' t) (v' t))
      (twinK E W)) :
    4*tri (constV (row u x)) (constV (row u y)) (act U (constV (row u y)))+
    tri (ribbon (row u x) (row (force m u) x)) (constV (row u y))
      (act W (constV (row u y)))=0 := by
  have f := (signal_twin kd ke (d.pos_row x) (d.pos_row y) (d.rise a p)
    (d.vel_row x) (d.vel_row y) (d.fall a p)).zero
      (d.first.signal_zero d.flat x y n) (d.second.signal_zero d.flat' x y n)
  rw [v₀,w,j,z,constV_scale,ribbon_multiple,show constV 0=0 by funext i;simp [constV]] at f
  exact couple_identity _ _ _ _ _ _ _ _ _ f
end Duo

end Horizon
