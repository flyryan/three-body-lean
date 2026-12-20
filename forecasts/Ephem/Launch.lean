module

public import Ephem.Values

@[expose] public section
noncomputable section
namespace Ephem

open Set Filter Real
open scoped Topology RealInnerProductSpace
open ThreeBody ThreeBody.Space ThreeBody.Space.Tidal ThreeBody.Space.Tidal.Passage
open ThreeBody.Space.Tidal.Scattering ThreeBody.Space.Burrau
open ThreeBody.Release
variable {M : Masses} {Q V P Z : Triple3} {f : ℝ → Triple3}
  {D : Set ℝ} {X Y:ℝ→E} {x y W:E}
  {a b c d e k s t T R u v l h S r : ℝ}
variable {B:Bounds M} {U A H p q m n w j ρ τ σ γ : ℝ}
open Flyout (left right left_pos right_pos)

open Seven (masses)
open Search (realize point)

def outgoing : Bounds masses := ⟨9/8,5/9,43/20,1/4, by norm_num,by norm_num [left,masses],
  by norm_num [right,masses],by norm_num,by norm_num⟩

lemma cap : outgoing.cap=9/4:=by
  rw [Bounds.cap,gm_first]
  apply (Real.sqrt_eq_iff_mul_self_eq (by norm_num [outgoing]) (by norm_num)).2
  norm_num [outgoing]

lemma constants : outgoing.work=27/2 ∧ outgoing.torque=729/128:=by
  rw [Bounds.work,cap,Bounds.torque]
  norm_num [outgoing,masses]

variable (g:Sample P Z)
include g

lemma Sample.gap : 32.6≤outgoing.gap P:=by
  have k:=g.full.1
  change 32.6≤ ‖awayA P‖-5/9*(9/8)
  linarith only [k]

lemma Sample.velocity : 2.327 ≤ Flyout.speed masses P Z:=by
  have p:0<‖awayA P‖:=lt_of_lt_of_le (by norm_num) g.full.1
  change 2.327≤⟪awayA P,awayA Z⟫/‖awayA P‖
  rw [le_div_iff₀ p]
  linarith only [g.rise.1,g.full.2]

lemma Sample.spin : 0.33 ≤ ‖Tidal.spin P Z‖:=by
  have r:=g.start.1
  have v:=g.speed.1
  have d:=g.radial
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [Tidal.spin,moment_norm]
  apply le_trans _ (sub_le_sub (mul_le_mul (pow_le_pow_left₀ (by norm_num) r 2)
    (pow_le_pow_left₀ (by norm_num) v 2) (sq_nonneg _) (sq_nonneg _))
      (pow_le_pow_left₀ (le_trans (by norm_num) d.1) d.2 2))
  norm_num

lemma Sample.tail (ha:0≤a) :
    outgoing.tail a P ≤ a/(2*(43/20)*32.6^2):=by
  exact div_le_div_of_nonneg_left ha (by norm_num)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) g.gap 2) (by norm_num))

lemma Sample.check : outgoing.Check P Z:=by
  have v:=g.velocity
  refine ⟨lt_of_lt_of_le (by norm_num) g.gap,lt_of_lt_of_le (by norm_num) v,?_,?_,?_⟩
  · rw [Bounds.surplus,show masses.G*masses.total=12 by norm_num [masses,Masses.total]]
    change (43/20:ℝ)^2≤_
    apply le_trans _ (sub_le_sub (pow_le_pow_left₀ (by norm_num) v 2)
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) g.gap))
    norm_num
  · rw [constants.1,gm_first]
    change _ < -(9/(9/8):ℝ)
    exact lt_of_le_of_lt (add_le_add g.binding.2 (g.tail (by norm_num))) (by norm_num)
  rw [constants.2]
  change 1/4+_ ≤ _
  linarith only [g.spin,g.tail (show (0:ℝ)≤729/128 by norm_num)]

lemma Sample.cost : Cost outgoing P Z (5/2) 4.416:=by
  constructor
  · rw [show masses.G*masses.total=12 by norm_num [masses,Masses.total]]
    change ‖awayA Z‖+(12/((43:ℝ)/20))/outgoing.gap P ≤ 5/2
    apply le_trans (add_le_add g.rate.2
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) g.gap))
    norm_num
  · norm_num [outgoing]
  · norm_num [outgoing,masses]

end Ephem
