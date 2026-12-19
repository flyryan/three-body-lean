module

public import Lath.Newton

@[expose] public section
noncomputable section
namespace Lath
open Set Filter Topology Polynomial

open Four Tilt
open Horizon hiding angle
open Beam Finset Ridge Wake Sail Loom Shadow
open scoped Matrix Classical
open Pier
variable {m X Y Z T W : Label→ℝ} {i j : Label} {P : Label→Label→ℝ}
  {L : Grid Label}
variable {u b : Row Label ℝ} {x y z : V ℝ} {k a : ℝ} {g : Profile}
variable {q v : ℝ → Row Label ℝ} {I : Set ℝ}
variable {τ : Equiv.Perm Label} {o : Bool} {r s : ℝ}
local notation "A₁" => (site m u x)
local notation "B₁" => (site m u y)
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))

lemma scaled (s : Separate m I q v u) (T : Label→ℝ) (x : V ℝ) :
    Head (fun t=>proj m T x (q t) /t)
      (pc (proj m T x u) - px * pc (proj m T x (force m u))) := by
  have h := (head_sum univ (f:=fun t i=>m i*T i*angle (atScale q t) x i)
    (p:=fun i=>pc (m i*T i) * shifted m u x i)
    (fun i _=> (head_const _).mul (first_column s x i))).mul
    (head_const (link m T T)⁻¹)
  convert h using 1
  · funext t
    simp only [proj,coeff,link,angle,atScale,Pi.smul_apply,smul_dotProduct,smul_eq_mul,
      mul_left_comm (m _*T _) (t⁻¹),←mul_sum,div_eq_mul_inv]
    ring
  simp only [proj,coeff,div_eq_mul_inv,link,shifted,col,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,map_mul,map_sum,mul_sum,sum_mul,←sum_sub_distrib]
  apply sum_congr rfl
  intros
  ring

namespace Frame
variable (p : Frame m X Y Z L) (d : Separate m I q v u) (l : Gives m q u b)
include p d l

lemma orbit (r : proj m T x u=0) (j : proj m T x (force m u)=0) :
    Normal (fun t=>proj m T x (q t)) (fun t=>proj m T x (v t))
      ((band m T X Y Z q).act (trace m X Y Z x q)) (proj m T x b) := by
  refine ⟨d.late.mono (fun _ k=>read_change (d.run.first _ k) m T x),?_,
    read_limit l r j,by rw [←r];exact read_tend d.speeds m T x⟩
  filter_upwards [d.late,eventually_gt_atTop (0:ℝ)] with t k h
  rw [←p.speed T x q h]
  exact read_change (d.run.second _ k) _ _ _

end Frame

end Lath
