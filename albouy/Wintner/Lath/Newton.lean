module

public import Lath.Sym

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

namespace Frame
variable (p : Frame m X Y Z L)
include p

lemma express (P : Label→Label→ℝ) (V : Label→ℝ) (i : Label) :
    flow m P V i=flow m P X i*coeff m X V + flow m P Y i*coeff m Y V +
    flow m P Z i*coeff m Z V := by
  simp only [flow,sum_mul,←sum_add_distrib]
  refine sum_congr rfl (fun j _=>?_ )
  rw [p.split V j i]
  ring

lemma matrix (T : Label→ℝ) (x : V ℝ) (q : ℝ→Row Label ℝ) (t : ℝ) :
    coeff m T (flow m (stone (atScale q t)) (angle (q t) x)) =
    (band m T X Y Z q).act (trace m X Y Z x q) t := by
  simp only [coeff,Block.act,band,entry,trace,proj,link,div_mul_eq_mul_div,←add_div]
  congr 1
  simp only [sum_mul,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [p.express _ (angle (q t) x)]
  simp only [coeff,link]
  ring

lemma speed (T : Label→ℝ) (x : V ℝ) (q : ℝ→Row Label ℝ) {t : ℝ} (k : 0<t) :
    proj m T x (force m (q t)) =
    (band m T X Y Z q).act (trace m X Y Z x q) t/t^2/t := by
  rw [←p.matrix,proj,←Loom.total,site,flow_level]
  have h (i j : Label) : stone (atScale q t) i j= t^3*stone (q t) i j := by
    rw [stone,stone,atScale,Pi.smul_apply,Pi.smul_apply,←smul_sub,
      norm_scale _ (inv_pos.mpr k),mul_inv_rev,inv_inv,mul_comm,mul_pow]
  simp only [coeff,link,flow,h,mul_left_comm (m _) (t^3),mul_assoc (t^3),
    mul_left_comm (m _*T _) (t^3),←mul_sum]
  field_simp
end Frame

end Lath
