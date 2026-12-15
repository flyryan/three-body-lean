module

public import ThreeBody.SpatialTuneApses
public import ThreeBody.SpaceFlyoutRadialExtrema

/-! # Strict minima and absence of additional close passes -/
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

lemma absolute_slope (hs : 0 < s) (hz : H.radial s = 0) (hd : H.force s ≠ 0) :
    ∀ᶠ u in 𝓝[≠] s, 0 < H.force s*(H.radius u - H.radius s) := by
  apply RadialPhase.turn_test (H.radial_rate hs.le) hz hd
  filter_upwards [lt_mem_nhds hs] with t ht
  exact ⟨1,one_pos,by rw [one_mul]; exact H.radius_rate ht.le⟩

lemma low_force (hs : 0 ≤ s) (h : H.radius s ≤ 1/10) : 0 < H.force s := by
  have he : -(421/100) ≤ 2*H.heat s+H.flux s := by
    linarith only [(H.energy hs).1,(abs_le.mp (H.influence hs)).1]
  rw [force]
  linarith only [mul_le_mul_of_nonneg_right he (H.size hs).1,h]

lemma high_force (hs : 0 ≤ s) (h : cos (H.angle s) = 1) : H.force s < 0 := by
  have he : 2*H.heat s+H.flux s ≤ -(379/100) := by
    linarith only [(H.energy hs).2,(abs_le.mp (H.influence hs)).2]
  have hh := (H.identity hs).1
  rw [h,mul_one,line] at hh
  rw [force]
  linarith only [mul_le_mul_of_nonneg_right he (H.size hs).1,hh,H.large hs]

lemma strict (n : ℕ) : RadialPhase.Low H.radius (H.tick n) := by
  have hp := H.low_force (H.tick_nonneg n) (H.close n)
  filter_upwards [H.absolute_slope (H.tick_pos n) (H.v_zero n) hp.ne'] with t ht
  exact sub_pos.mp (pos_of_mul_pos_right ht hp.le)

lemma locate (hs : 0 < s) (hm : IsLocalMin H.radius s) : ∃ n, s = H.tick n := by
  have hv := (H.radius_rate hs.le).deriv.symm.trans hm.deriv_eq_zero
  have hz := (H.identity hs.le).2
  rw [hv,eq_comm,mul_eq_zero,neg_eq_zero] at hz
  have hc := sin_sq_add_cos_sq (H.angle s)
  rw [hz.resolve_left (H.amp_pos hs.le).ne',zero_pow (by decide),zero_add] at hc
  apply (H.deep_iff hs.le).mp
  rcases sq_eq_one_iff.mp hc with ha|ha
  · have hp := H.high_force hs.le ha
    obtain ⟨u,hu,hw⟩ := ((H.absolute_slope hs hv hp.ne).and
      (mem_nhdsWithin_of_mem_nhds hm)).exists
    exact False.elim (hu.not_ge (mul_nonpos_of_nonpos_of_nonneg hp.le (sub_nonneg.mpr hw)))
  exact ha

end Sweep

end Tidal.Shooting.Slow

end ThreeBody.Space
