module

public import ThreeBody.SpaceFlyoutCoulombThirdPower

/-! # The parabolic pair is visible in the excess of the moment of inertia -/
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
open Detection (positive_gravity)
open Ejection (Ejected)
variable {h u : ℝ}

namespace Channel
variable (j : Channel M e D f)

open BoundedPair (binding)

lemma mass_identity (M : Masses) : binding M / gm M = innerMass M := by
  have h := add_pos M.h₂ M.h₃
  have k := M.grav
  unfold binding gm innerMass
  field_simp

lemma paired_top (hh : j.limit = 0) : Tendsto (pairing f) atTop atTop := by
  have h := Real.sqrt_pos.mpr (mul_pos two_pos (gm_pos M))
  apply ((j.marginal_speed hh).pos_mul_atTop h
    (Real.tendsto_sqrt_atTop.comp (j.leaves hh.ge))).congr'
  filter_upwards [j.outward hh.ge] with t ht
  exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr ht.2.1).ne'

lemma tide_turns (hh : j.limit = 0) :
    Tendsto (fun t => lengthAt f t * residual M e f t + gm M) atTop (𝓝 (gm M)) := by
  simpa only [zero_add] using (j.vanishes hh).add_const (gm M)

lemma excess_rate (g : Forward M e D f) (hh : j.limit = 0) :
    Tendsto (fun t => (dilationAt M f t-2*e*t)/pairing f t) atTop (𝓝 (innerMass M)) := by
  have hk := gm_pos M
  have hi := (j.potential_product hh).div (j.tide_turns hh) hk.ne'
  rw [mass_identity] at hi
  apply quotient (j.paired_top hh) _ hi
  filter_upwards [j.late,j.outward hh.ge,(j.tide_turns hh).eventually_const_lt hk]
    with t ht h hv
  have hp := j.pos ht
  have hr := h.2.1
  have hs : residual M e f t + gm M / lengthAt f t =
      (lengthAt f t*residual M e f t+gm M) / lengthAt f t := by field_simp
  refine ⟨_,by rw [hs];exact (div_pos hv hr).le,h.2.2.2,?_⟩
  convert! (g.dil_rate hp.le (j.ordinary ht hr)).sub ((hasDerivAt_id' t).const_mul (2*e)) using 1
  rw [Pi.div_apply,hs,mul_one,add_sub_cancel_left]
  field_simp

theorem excess_ratio (g : Forward M e D f) (hh : j.limit = 0) :
    Tendsto (fun t => (inertiaAt M f t-2*e*t^2)/lengthAt f t^2) atTop (𝓝 (innerMass M)) := by
  have hi := (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (j.leaves hh.ge)
  apply quotient (q:=fun t => lengthAt f t^2) hi _ (j.excess_rate g hh)
  filter_upwards [eventually_gt_atTop j.T,j.outward hh.ge] with t ht h
  have hp := (j.pos ht.le).le
  have hx := h.1
  refine ⟨_,(mul_pos two_pos hx).le,j.squared ht,?_⟩
  convert! (g.size_rate hp).sub (((hasDerivAt_id' t).pow 2).const_mul (2*e)) using 1
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  field_simp

def signature (M : Masses) := innerMass M ^ 3 * (9/2 * gm M)^2

theorem excess (g : Forward M e D f) (hh : j.limit = 0) :
    Tendsto (fun t => (inertiaAt M f t - 2*e*t^2)^3/t^4) atTop (𝓝 (signature M)) := by
  apply (((j.excess_ratio g hh).pow 3).mul ((j.parabolic hh).pow 2)).congr'
  filter_upwards [j.outward hh.ge,j.late] with t h ht
  have hp := j.pos ht
  have hr := h.2.1
  field_simp

end Channel

end Tidal.LongRange

end ThreeBody.Space
