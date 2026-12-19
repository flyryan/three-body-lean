module

public import Horizon.Impulse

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
  {u b b' : Row Label ℝ} {n x y : V ℝ} {i j : Label}

lemma lever_raw (x a : V ℝ) :
    (constV x ⬝ᵥ ribbon x a)*(pc (len x)⁻¹)^7=first (profile x a)*(pc (len x)⁻¹)^5 := by
  by_cases z : x=0
  · subst x
    have t : len (0:V ℝ)=0 := by simp [len,root_real]
    simp [t]
  rw [ribbon_again z,←len_sq,mul_right_comm,←map_pow,←map_mul,
    show (len x)^2 * ((len x)⁻¹)^7 = ((len x)⁻¹)^5 by field_simp [(len_pos z).ne'],
    map_pow,mul_comm]

set_option maxHeartbeats 600000 in
lemma Duo.surge_rate_pair (d : Duo m I q v q' v' u b b') :
    PairK (fun t=>rate m (atScale q t) (v t)) (fun t=>rate m (atScale q' t) (v' t))
      (twinK (inferred m u) (surgeRate m u (b-b'))) := by
  intro i j
  have e := d.pair_inv i j
  dsimp only at e
  refine (((Twin.same (head_const (-3*m j))).mul ((d.pair_vel i j).dot
    (d.pair_pos i j))).mul (e.pow 5)).pair (d.first.infer i j) ?_
  rw [DualNumber.snd_mul,snd_pow,DualNumber.snd_mul,fst_mul,couple_main,couple_dot,
    zero_dotProduct,add_zero,pivot_dot,lever_dot]
  simp only [surgeRate,bias,map_mul,map_neg,map_ofNat,map_pow,smul_eq_mul,nsmul_eq_mul,
    primal,tangent_part,fst_pow,zero_mul,add_zero]
  have a := lever_raw (pairs u i j) (pairs (force m u) i j)
  rw [←chart] at a
  norm_num
  linear_combination 15*pc (m j) * lever m u (b-b') i j * invr (chart m u i j)^7 * a

end Horizon
