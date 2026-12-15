module

public import ThreeBody.SpatialTuneRates

/-! # Time shift and angular momentum variation between matched passages -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Shooting.Slow
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt clearance Floor)
open RadialPhase (Leg Frequency Clock lenz pairing instant)
open Tilt (mass initial axis base normal)
variable {D D' : Set ℝ} {Q V P Z : Triple3} {f g : ℝ → Triple3}
  {x y w W U A B C : E} {L v l h θ : ℝ} {p q : ℝ}

namespace Sweep
variable (H : Sweep p k)

lemma runway_mono (hb : 1 ≤ b) (hst : s ≤ t) : runway b s ≤ runway b t := by
  unfold runway
  exact add_le_add_right (mul_le_mul_of_nonneg_left hst (by have := zero_lt_one.trans_le hb; positivity)) _

lemma band_motion {z : ℝ → Point} (hs : 0 ≤ s) (ht : s ≤ t)
    (hb : 1 ≤ b) (hc : ∀ s ≥ 0, Band (runway b s) (z s))
    (hu : ∀ s ≥ 0, System z s) :
    ‖(z t).j-(z s).j‖ ≤ 3/(runway b s)^3*(t-s) := by
  apply norm_image_sub_le_of_norm_deriv_le_segment' (f:=fun u => (z u).j)
    (f':=fun u => (z u).dj) (a:=s) (b:=t)
    (fun u h => ((hu u (hs.trans h.1)).rotation).hasDerivWithinAt) _
    t (right_mem_Icc.mpr ht)
  intro u h
  have hz := hc u (hs.trans h.1)
  have hw : 0 < runway b s := lt_of_lt_of_le (by norm_num) (runway_floor hb hs)
  have hh := pow_le_pow_left₀ hw.le (runway_mono hb h.1) 3
  have hk := pow_pos hw 3
  have he := (div_le_div₀ (by norm_num : 0 ≤ (11/5:ℝ)) le_rfl hk hh)
  rw [Point.dj,norm_smul_of_nonneg (z u).r_nonneg]
  apply (mul_le_mul hz.short ((moment_le _ _).trans
    (mul_le_mul hz.short (hz.tidal.trans he) (norm_nonneg _) (by norm_num)))
      (norm_nonneg _) (by norm_num)).trans
  field_simp
  norm_num

namespace Matched
variable {δ : ℝ} {F : Sweep p k} {G : Sweep q l} (K : Matched F G b δ)
include K

lemma clocks (hs : 0 ≤ s) :
    |F.angle s-G.angle s| ≤ runway b s*δ/20*s := by
  have he := norm_image_sub_le_of_norm_deriv_le_segment' (f:=fun t => F.angle t-G.angle t)
    (f':=fun t => F.speed t-G.speed t) (a:=0) (b:=s) (C:=runway b s*δ/20)
    (fun t h => ((F.angle_rate h.1).sub (G.angle_rate h.1)).hasDerivWithinAt)
    (fun t h => (K.rate h.1).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (runway_mono K.joint.speed h.2.le) K.joint.pos.le)
      (by norm_num))) s (right_mem_Icc.mpr hs)
  simpa only [F.angle_zero,G.angle_zero,sub_zero,Real.norm_eq_abs] using he

end Matched

end Sweep

end Tidal.Shooting.Slow

end ThreeBody.Space
