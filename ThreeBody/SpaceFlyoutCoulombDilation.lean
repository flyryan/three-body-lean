module

public import ThreeBody.SpaceFlyoutCoulombRelease

/-! # The internal virial estimate across arbitrary prior contacts -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open scoped ComplexConjugate
namespace Tidal.LongRange
open Burrau
open Ejection (jacobi separation force)
open BoundedPair (lengthAt Outcome turn)
open RadialPhase (Clock Repeats)
open Average (leading torque coefficient depth minima)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {Q V P : Triple3}
  {e t T s a b c ℓ r θ γ v : ℝ} {x y w d W U A B C L : E}
  {Y X Z J g : ℝ → E} {n : ℕ}
open RadialPhase (instant outside pairing)
open Flyout (innerMass outerMass inner_pos outer_pos left right left_pos right_pos)
open Detection (positive_gravity dilation radial effect)
open Ejection (Ejected)
variable {h u : ℝ}

namespace Channel
variable (j : Channel M e D f)

lemma inst_cont (ht : j.T ≤ t) : ContinuousAt (instant M e f) t := by
  have hs := j.apart ht
  obtain ⟨ha,hb⟩ := lt_min_iff.mp hs
  have hc := (j.law ht).cont
  have ho : ContinuousAt (fun u => outside M (f u)) t :=
    (continuousAt_const.div (hc.snd.fst.sub hc.fst).norm ha.ne').add
      (continuousAt_const.div (hc.snd.snd.sub hc.fst).norm hb.ne')
  have hv := (Ejection.spectator_law j.H (j.future ht) hs).continuousAt
  exact (continuousAt_const.add (continuousAt_const.mul
    ((continuousAt_const.mul ho).sub ((hv.norm.pow 2).div_const 2)))).div_const _

lemma weighted (ht : j.T ≤ t) :
    lengthAt f t * ‖pair (deriv f t)‖^2 ≤
      2*instant M e f t*lengthAt f t + 2*gm M := by
  have h : 0 ≤ lengthAt f t := norm_nonneg _
  by_cases hz : lengthAt f t = 0
  · rw [hz,zero_mul,mul_zero,zero_add]
    exact (mul_pos two_pos (gm_pos M)).le
  have hz := lt_of_le_of_ne h (Ne.symm hz)
  have hi := RadialPhase.instant_eq (j.law ht) (j.ordinary ht hz)
  rw [hi,specific]
  change _ ≤ 2*(_-gm M/lengthAt f t)*_+_
  apply le_of_eq
  field_simp
  ring

lemma kinetic (ht : j.T ≤ t) :
    pairing f t ^ 2 ≤ lengthAt f t * (2*instant M e f t*lengthAt f t + 2*gm M) := by
  refine le_trans (b:=lengthAt f t * (lengthAt f t * ‖pair (deriv f t)‖^2)) ?_
    (mul_le_mul_of_nonneg_left (j.weighted ht) (norm_nonneg _))
  rw [←sq_abs]
  apply (pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (pair (f t))
    (pair (deriv f t))) 2).trans
  rw [mul_pow,sq,mul_assoc]; exact le_rfl

lemma virial (ht : j.T ≤ t) (hr : 0 < lengthAt f t) :
    HasDerivAt (pairing f) (2*instant M e f t+gm M/lengthAt f t+Detection.effect M f t) t := by
  have ho := j.ordinary ht hr
  obtain ⟨_,hf,ha⟩ := (j.law ht).regular ho
  rw [RadialPhase.instant_eq (j.law ht) ho]
  exact Detection.virial hf.hasDerivAt ha hr

lemma dil_cont (ht : j.T < t) : ContinuousAt (pairing f) t := by
  rcases (show 0 ≤ lengthAt f t from norm_nonneg _).eq_or_lt with hz|hz
  · have hv : pairing f t = 0 := RadialPhase.pairing_zero hz.symm
    rw [ContinuousAt,hv]
    have hc := j.continuous ht.le
    have h := (hc.mul ((((j.inst_cont ht.le).const_mul 2).mul hc).add
      (continuousAt_const (y:=2*gm M)))).sqrt.tendsto
    refine squeeze_zero_norm' ?_ (by simpa only [Pi.mul_apply,←hz,zero_mul,Real.sqrt_zero] using h)
    filter_upwards [lt_mem_nhds ht] with u hu
    exact Real.le_sqrt_of_sq_le (by simpa only [Real.norm_eq_abs,sq_abs,Pi.mul_apply,Pi.add_apply] using j.kinetic hu.le)
  exact (j.virial ht.le hz).continuousAt

lemma squared (ht : j.T < t) :
    HasDerivAt (fun s => lengthAt f s ^ 2) (2*pairing f t) t := by
  apply BoundedPair.patch_rate (g:=fun s => 2*pairing f s)
    ((j.continuous ht.le).pow 2) ((j.dil_cont ht).const_mul 2)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (j.H.near (j.future ht.le)),
    (j.law ht.le).isolated] with u hu ho
  have hi := (hu.regular ho).2.1.hasDerivAt
  convert! (pair_deriv hi).norm_sq using 1

end Channel

end Tidal.LongRange

end ThreeBody.Space
