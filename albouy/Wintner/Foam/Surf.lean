module

public import Foam.Jet

@[expose] public section
noncomputable section
namespace Foam
open Set Filter Topology Polynomial

open Four
open Tilt hiding pairs
open Horizon hiding grav pivot_dot lever_dot angle interaction predicted inferred chart pairs Duo bias pivot lever surge surgeRate
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r s : ℝ} {i j : ι}
open Sail
local notation "dp" => DualNumber ps
open TrivSqZeroExt
variable {g : Profile} {n : V ℝ}
open Shadow
local notation "D" => dye m u g

lemma Lifted.pair {z : ps} {f : ℝ → ℝ} {a : dp} {p d : ps} (b : Lifted z f a)
    (h : Head f p) (k : a.snd=d) : Lifted z f (dual p d) := by
  rw [show dual p d=a from TrivSqZeroExt.ext (h.unique b.head) k.symm]
  exact b

def Jointly (w : ps) (x : ℝ→ι→ι→ℝ) (a : ι→ι→dp) :=
  ∀ i j,Lifted w (fun t=>x t i j) (a i j)

namespace Visit
variable (d : Visit m I q v u b g)
include d

lemma surge_pair :
    Jointly (denom g) (fun t=>grav m (atScale q t))
      (board (predicted m u) (surge m u D)) := by
  intro i j
  have e := d.pair_inv i j
  dsimp only at e
  refine ((Lifted.fixed _ (m j)).mul (e.pow 3)).pair (Sail.predict d.first i j) ?_
  have k := Shadow.lever_dot (b:=D) (b':=0) m u i j
  rw [sub_zero,show pairs (0:Row ι ℝ) i j=0 by simp [pairs],sub_zero] at k
  rw [DualNumber.snd_mul,snd_pow,k]
  simp only [surge,bias,map_mul,map_pow,smul_eq_mul,nsmul_eq_mul,primal,tangent_part,
    zero_mul,add_zero]
  norm_num
  ring

lemma surge_rate_pair :
    Jointly (denom g) (fun t=>rate m (atScale q t) (v t))
      (board (inferred m u) (surgeRate m u D)) := by
  intro i j
  have e := d.pair_inv i j
  dsimp only at e
  refine (((Lifted.fixed _ (-3*m j)).mul ((d.pair_vel i j).dot
    (d.pair_pos i j))).mul (e.pow 5)).pair (Sail.infer d.first i j) ?_
  have k := Shadow.lever_dot (b:=D) (b':=0) m u i j
  have h := Shadow.pivot_dot (b:=D) (b':=0) u i j
  rw [sub_zero,show pairs (0:Row ι ℝ) i j=0 by simp [pairs],sub_zero] at k h
  rw [DualNumber.snd_mul,snd_pow,DualNumber.snd_mul,fst_mul,couple_main,couple_dot,
    zero_dotProduct,add_zero,h,k]
  simp only [surgeRate,bias,map_mul,map_neg,map_ofNat,map_pow,smul_eq_mul,nsmul_eq_mul,
    primal,tangent_part,fst_pow,zero_mul,add_zero]
  have a := lever_raw (pairs u i j) (pairs (force m u) i j)
  rw [←chart] at a
  norm_num
  linear_combination 15*pc (m j) * lever m u D i j * invr (chart m u i j)^7 * a

end Visit

end Foam
