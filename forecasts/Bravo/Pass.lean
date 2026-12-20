module

public import Bravo.Measure

@[expose] public section
noncomputable section
namespace Bravo
open Set Filter Real
open scoped Topology RealInnerProductSpace
open ThreeBody ThreeBody.Space ThreeBody.Space.Tidal ThreeBody.Space.Tidal.Passage
open ThreeBody.Space.Tidal.Scattering ThreeBody.Space.Burrau
open ThreeBody.Release
open Ephem
open Newton.Pythagoras
open Search (realize point)
open Flyout (left right left_pos right_pos)
variable {M : Masses} {Q V P Z : Triple3} {f : ℝ → Triple3}
  {D : Set ℝ} {X Y:ℝ→E} {x y W:E}
  {a b c d e k s t T R u v l h S r : ℝ}
variable {B:Bounds M} {U A H p q m n w j ρ τ σ γ : ℝ}
def outbound : Bounds system := ⟨12.96,85/162,4,1, by norm_num,by norm_num [left,system],
  by norm_num [right,system],by norm_num,by norm_num⟩

lemma cap : outbound.cap=32.4:=by
  rw [Bounds.cap,gravity]
  apply (Real.sqrt_eq_iff_mul_self_eq (by norm_num [outbound]) (by norm_num)).2
  norm_num [outbound]

lemma constants : outbound.work=2332.8 ∧ outbound.torque=9069.9264:=by
  rw [Bounds.work,cap,Bounds.torque]
  norm_num [outbound,system]

variable (g:Snapshot P Z)
include g

lemma Snapshot.gap : 50.9≤outbound.gap P:=by
  have k:=g.full.1
  change 50.9≤ ‖outer P‖-85/162*(12.96)
  linarith only [k]

lemma Snapshot.velocity : 4.94 ≤ Flyout.speed system P Z:=by
  have p:0<‖outer P‖:=lt_of_lt_of_le (by norm_num) g.full.1
  change 4.94≤⟪outer P,outer Z⟫/‖outer P‖
  rw [le_div_iff₀ p]
  linarith only [g.rise.1,g.full.2]

lemma Snapshot.spin : 1.8 ≤ ‖Tidal.spin P Z‖:=by
  have r:=g.start.1
  have v:=g.speed.1
  have d: |⟪pair P,pair Z⟫|≤ 7.3526 := abs_le.mpr ⟨g.radial.1,by linarith only [g.radial.2]⟩
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [Tidal.spin,moment_norm]
  apply le_trans _ (sub_le_sub (mul_le_mul (pow_le_pow_left₀ (by norm_num) r 2)
    (pow_le_pow_left₀ (by norm_num) v 2) (sq_nonneg _) (sq_nonneg _))
      (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) d 2))
  norm_num

lemma Snapshot.tail (ha:0≤a) :
    outbound.tail a P ≤ a/(2*(4)*50.9^2):=by
  exact div_le_div_of_nonneg_left ha (by norm_num)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) g.gap 2) (by norm_num))

lemma Snapshot.check : outbound.Check P Z:=by
  have v:=g.velocity
  refine ⟨lt_of_lt_of_le (by norm_num) g.gap,lt_of_lt_of_le (by norm_num) v,?_,?_,?_⟩
  · rw [Bounds.surplus,show system.G*system.total=198 by norm_num [system,Masses.total]]
    change (4:ℝ)^2≤_
    apply le_trans _ (sub_le_sub (pow_le_pow_left₀ (by norm_num) v 2)
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) g.gap))
    norm_num
  · rw [constants.1,gravity]
    change _ < -(162/(12.96):ℝ)
    exact lt_of_le_of_lt (add_le_add g.binding.2 (g.tail (by norm_num))) (by norm_num)
  rw [constants.2]
  change 1+_ ≤ _
  linarith only [g.spin,g.tail (show (0:ℝ)≤9069.9264 by norm_num)]

lemma Snapshot.cost : Cost outbound P Z 6 9070:=by
  constructor
  · rw [show system.G*system.total=198 by norm_num [system,Masses.total]]
    change ‖outer Z‖+(198/4)/outbound.gap P ≤ 6
    apply le_trans (add_le_add g.rate.2
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) g.gap))
    norm_num
  · norm_num [outbound]
  · norm_num [outbound,system]

end Bravo
