module

public import ThreeBody.SpaceFlyoutRadialFrequency

/-! # A continuous radial pairing and the actual force error -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace RadialPhase
open BoundedPair (Tail Outcome lengthAt clearance)
open Detection (innerRadius rho positive_gravity)
open Flyout (innerMass outerMass inner_pos outer_pos left_pos right_pos)
open Ejection (separation jacobi radialSpeed)
open Scattering (Decay Tracks fixed limited integrate)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k l h : ℝ}
lemma field_estimate (M : Masses) (hd : 0 < d) (hs : d ≤ separation P) :
    ‖Bounds.field M P‖ ≤ 2*(M.G*M.m₁)*‖pair P‖/d^3 := by
  have h := mul_pos M.grav M.h₁
  obtain ⟨ha,hc⟩ := le_min_iff.mp hs
  have hl := Newton.pull_lip hd hc ha
  rw [sub_sub_sub_cancel_right,←show pair P = P.2.2 - P.2.1 from rfl,
    norm_sub_rev (pull _)] at hl
  rw [Bounds.field,norm_smul,Real.norm_of_nonneg h.le]
  exact (mul_le_mul_of_nonneg_left hl h.le).trans (by apply le_of_eq; ring)

lemma pairing_zero (h : lengthAt f t = 0) : pairing f t = 0 := by
  rw [pairing,show pair (f t) = 0 from norm_eq_zero.mp h,inner_zero_left]

namespace Leg
variable (g : Leg M f)

include g in
lemma tide : Decay 3 (fun t => Bounds.field M (f t)) := by
  have hp := mul_pos two_pos (mul_pos M.grav M.h₁)
  apply g.scaled (mul_pos hp g.tail.pos).le
  filter_upwards [g.late] with t ht
  apply (field_estimate M (g.tail.positive ht) (g.tail.clear ht)).trans
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (g.tail.short t ht).le hp.le)
    (pow_pos (g.tail.positive ht) _).le

lemma length_cont (ht : g.T ≤ t) : ContinuousAt (lengthAt f) t :=
  (pair_cont.continuousAt.comp (g.physical ht).cont).norm

lemma instant_cont (ht : g.T ≤ t) : ContinuousAt (instant M g.e f) t := by
  have hs := g.separation_pos ht
  obtain ⟨ha,hb⟩ := lt_min_iff.mp hs
  have h := (g.physical ht).cont
  have ho : ContinuousAt (fun u => outside M (f u)) t :=
    (continuousAt_const.div (h.snd.fst.sub h.fst).norm ha.ne').add
      (continuousAt_const.div (h.snd.snd.sub h.fst).norm hb.ne')
  have hv := (Ejection.spectator_law g.law (g.inside ht) hs).continuousAt
  exact (continuousAt_const.add (continuousAt_const.mul
    ((continuousAt_const.mul ho).sub ((hv.norm.pow 2).div_const 2)))).div_const _

lemma pairing_rate (ht : g.T ≤ t) (ho : Sundman.ordinary (f t)) :
    HasDerivAt (pairing f) (2*instant M g.e f t + gm M / lengthAt f t +
      Detection.effect M f t) t := by
  have H := g.physical ht
  obtain ⟨_,hf,ha⟩ := H.regular ho
  rw [instant_eq H ho]
  exact Detection.virial hf.hasDerivAt ha (norm_pos_iff.mpr ((ordinary_edges _).mp ho).2.1)

lemma pairing_cont (ht : g.T < t) : ContinuousAt (pairing f) t := by
  rcases (show 0 ≤ lengthAt f t from norm_nonneg _).eq_or_lt with hz|hz
  · let K := BoundedPair.allowance M g.e g.L (gap g g.T)
    rw [ContinuousAt,pairing_zero hz.symm]
    refine squeeze_zero_norm' (a:=fun u => √(lengthAt f u*K)) ?_ ?_
    · filter_upwards [lt_mem_nhds ht] with u hu
      apply Real.le_sqrt_of_sq_le
      rw [Real.norm_eq_abs]
      apply (pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2).trans
      rw [mul_pow,sq,mul_assoc]
      exact mul_le_mul_of_nonneg_left (g.pair_rate hu.le) (norm_nonneg _)
    simpa only [Pi.mul_apply,←hz,zero_mul,Real.sqrt_zero] using
      ((g.length_cont ht.le).mul (continuousAt_const (y:=K))).sqrt.tendsto
  exact (g.pairing_rate ht.le (Ejection.outside_regular (g.separation_pos ht.le) hz)).continuousAt

end Leg

end RadialPhase
end Tidal

end ThreeBody.Space
