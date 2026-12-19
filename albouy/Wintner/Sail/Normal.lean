module

public import Sail.Apply

@[expose] public section
noncomputable section
namespace Sail
open Set Filter Topology Polynomial

open Four Tilt
open Horizon hiding angle interaction
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r s : ℝ} {i j : ι}
variable {L : Grid ι} {W : Row ι ℝ} {Z : ι → ℝ} {a b₁ c d : ℝ}

lemma across_d (m : ι → ℝ) (q v : ℝ → Row ι ℝ) (z : V ℝ) (r : ℝ)
    {t : ℝ} (e : 0<t) :
    sheet (rate m (atScale q t) (v t)) (fun j=>height q z r j t)+
      sheet (grav m (atScale q t)) (fun j=>t*vert v z r j t) =
        t^4 • change m (q t) (v t) z := by
  have f := sheet_shift (rate m (atScale q t) (v t))
    (X:=fun j=>height q z r j t) (Y:=(1:ℝ) • angle (q t) z)
    (fun i j=>by simp only [height,angle,one_smul,sub_sub_sub_cancel_right])
  have g := sheet_shift (grav m (atScale q t))
    (X:=fun j=>t*vert v z r j t) (Y:=t • angle (v t) z)
    (fun i j=>by simp only [vert,angle,Pi.smul_apply,smul_eq_mul,←mul_sub,sub_sub_sub_cancel_right])
  rw [f,g,grav_scale m q e,rate_scale m q v e,sheet_scale,sheet_scale,mul_one,←pow_succ,
    change,smul_add]

lemma normal_force (s : Separate m I q v u) (l : Gives m q u b) (e : ∀ i,u i ⬝ᵥ z=r) (i : ι) :
    Head (fun t=>t^3*angle (force m (q t)) z i)
      (sheet (predicted m u) (col (angle b z)) i) := by
  refine (sheet_head (predict s) (f:=fun t j=>height q z r j t)
    (X:=col (angle b z)) (s.normal_head l e) i).congr ?_
  filter_upwards [eventually_gt_atTop 0] with t p
  change tide m q z r i t=t^3*(force m (q t) i ⬝ᵥ z)
  rw [←vertical_force m q z r i p]
  field_simp

lemma normal_change (s : Separate m I q v u) (l : Gives m q u b) (e : ∀ i,u i ⬝ᵥ z=r) (i : ι) :
    Head (fun t=>t^4*change m (q t) (v t) z i)
      (sheet (inferred m u) (col (angle b z)) i) := by
  have h := (sheet_head (infer s) (f:=fun t j=>height q z r j t)
    (X:=col (angle b z)) (s.normal_head l e) i).add
      (sheet_head (predict s) (f:=fun t j=>t*vert v z r j t)
        (X:=0) (s.normal_speed l e) i)
  have w : sheet (predicted m u) 0 i=0 := by simp [sheet]
  rw [w,add_zero] at h
  refine h.congr ?_
  filter_upwards [eventually_gt_atTop 0] with t p
  exact congrFun (across_d m q v z r p) i

lemma normal_v (s : Separate m I q v u) (l : Gives m q u b) (e : ∀ i,u i ⬝ᵥ z=r) (σ : Label → ι) :
    Leads (fun t=>t • row (v t ∘ σ) z) 0 := by
  intro i
  have k := s.normal_speed l e
  have w := (k (σ i.succ)).sub (k (σ 0))
  simp only [vert,←mul_sub,sub_sub_sub_cancel_right,sub_zero] at w
  simpa only [Pi.zero_apply,Pi.smul_apply,smul_eq_mul,row_entry',Function.comp_apply] using w

end Sail
