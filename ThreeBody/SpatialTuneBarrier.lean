module

public import ThreeBody.SpatialTuneSign

/-! # Spin cannot become nonpositive again once positive -/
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

open Tilt (base_norm axis_norm pace_min initial_radius initial_offset oblique torque_sign drive factor factor_rate factor_pos)
open RadialPhase (response)

namespace Trial
variable (H : Trial p k D f)
include H

lemma nonpositive (ht : 0 ≤ t) (hs : t ≤ s) (hb : signed f s ≤ 0)
    (ha : a ∈ Icc t s) : signed f a ≤ 0 := by
  let P := fun u => Tilt.factor u * signed f u
  have hp (u : ℝ) (hu : 0 ≤ u) :
      HasDerivAt P (1/(100+u)^2 * signed f u + Tilt.factor u * drive (f u)) u :=
    (factor_rate hu).mul (H.signed_rate hu)
  by_contra! h
  obtain ⟨u,hu,hg⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hs)
    (show ContinuousOn P (Icc t s) from
      fun u hu => (hp u (ht.trans hu.1)).continuousAt.continuousWithinAt)
  have htu : 0 < P u := (mul_pos (factor_pos (ht.trans ha.1)).1 h).trans_le (hg ha)
  have hus : u < s := hu.2.lt_of_ne (by
    rintro rfl
    exact htu.not_ge (mul_nonpos_of_nonneg_of_nonpos (factor_pos (ht.trans hs)).1.le hb))
  have hx := factor_pos (ht.trans hu.1)
  have hj : 0 < signed f u := pos_of_mul_pos_right htu hx.1.le
  have he := H.adverse (ht.trans hu.1)
  rw [abs_of_pos hj] at he
  have hq := mul_le_mul_of_nonneg_left he hx.1.le
  have h0 := ht.trans hu.1
  have hy : 0 < 1/(100+u)^2*signed f u := by positivity
  obtain ⟨w,hw,hw'⟩ := Tilt.rises (hp u h0)
    (by linarith only [hq,mul_lt_mul_of_pos_right hx.2 hy]) hus
  exact hw'.not_ge (hg (show w ∈ Icc t s from ⟨hu.1.trans hw.1.le,hw.2.le⟩))

lemma vanishes (ht : 0 ≤ t) (hs : t ≤ s)
    (h₀ : 0 ≤ signed f t) (hb : signed f s ≤ 0)
    (ha : a ∈ Icc t s) : signed f a = 0 := by
  let P := fun u => signed f u / Tilt.factor u
  let R := fun u => (drive (f u) * Tilt.factor u - signed f u * (1/(100+u)^2))/(Tilt.factor u)^2
  have hp (u : ℝ) (hu : 0 ≤ u) : HasDerivAt P (R u) u :=
    (H.signed_rate hu).div (factor_rate hu) (factor_pos hu).1.ne'
  have hm : MonotoneOn P (Icc t s) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f':=R) (convex_Icc t s)
      (fun u hu => (hp u (ht.trans hu.1)).continuousAt.continuousWithinAt)
      (fun u hu => (hp u (ht.trans (interior_subset hu).1)).hasDerivWithinAt)
    intro u hu
    have hx := ht.trans (interior_subset hu).1
    have hj := H.nonpositive ht hs hb (interior_subset hu)
    have he := H.adverse hx
    rw [abs_of_nonpos hj,neg_mul_neg] at he
    apply div_nonneg _ (sq_nonneg _)
    apply sub_nonneg.mpr
    have hy : 1/(100+u)^2 * signed f u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hj
    rw [mul_comm (signed f u)]
    exact (le_mul_of_le_one_right hy (factor_pos hx).2.le).trans
      (mul_le_mul_of_nonneg_right he (factor_pos hx).1.le)
  have hh : 0 ≤ P a :=
    (div_nonneg h₀ (factor_pos ht).1.le).trans (hm (left_mem_Icc.mpr hs) ha ha.1)
  change 0 ≤ signed f a / Tilt.factor a at hh
  rw [le_div_iff₀ (factor_pos (ht.trans ha.1)).1,zero_mul] at hh
  exact le_antisymm (H.nonpositive ht hs hb ha) hh

end Trial

end Tidal.Shooting.Slow

end ThreeBody.Space
