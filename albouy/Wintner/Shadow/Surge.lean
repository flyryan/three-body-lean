module

public import Shadow.Impulse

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

set_option maxHeartbeats 600000 in
lemma Duo.surge_rate_pair (d : Duo m I q v q' v' u b b') :
    Joint (fun t=>rate m (atScale q t) (v t)) (fun t=>rate m (atScale q' t) (v' t))
      (board (inferred m u) (surgeRate m u (b-b'))) := by
  intro i j
  have e := d.pair_inv i j
  dsimp only at e
  refine (((Twin.same (head_const (-3*m j))).mul ((d.pair_vel i j).dot
    (d.pair_pos i j))).mul (e.pow 5)).pair (Sail.infer d.first i j) ?_
  rw [DualNumber.snd_mul,snd_pow,DualNumber.snd_mul,fst_mul,couple_main,couple_dot,
    zero_dotProduct,add_zero,pivot_dot,lever_dot]
  simp only [surgeRate,bias,map_mul,map_neg,map_ofNat,map_pow,smul_eq_mul,nsmul_eq_mul,
    primal,tangent_part,fst_pow,zero_mul,add_zero]
  have a := lever_raw (pairs u i j) (pairs (force m u) i j)
  rw [←chart] at a
  norm_num
  linear_combination 15*pc (m j) * lever m u (b-b') i j * invr (chart m u i j)^7 * a

end Shadow
