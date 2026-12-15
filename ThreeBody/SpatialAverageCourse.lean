module

public import ThreeBody.SpatialAverageTilt

/-! # Uniform control of the escape speed and the limiting line -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Average
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt)
open RadialPhase (Linear Repeats profile)
variable {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3}
  {x y w d W U A B C : E} {L v l h θ : ℝ}

open Shooting.Tilt (Chosen initial mass)
variable {p v : ℝ}
open Shooting.Tilt (axis base axis_norm base_norm)
variable (g : Chosen v k D f) (m : Match v f (mass.energyOf initial (Shooting.Tilt.velocity v k)) l θ W d)

include g m

lemma course : v * ‖W - v • axis‖ ≤ 1/140 := by
  obtain ⟨V,hV,_,hh⟩ := g.tail.velocity_limit g.run.flight
  have he := tendsto_nhds_unique hV m.tilt.outer
  subst V
  have hb := hh 0 le_rfl
  rw [g.start_speed,Shooting.Tilt.gravity] at hb
  have hp := g.fast
  have hc := g.clear le_rfl
  have hq := mul_le_mul (Shooting.Tilt.pace_le hp) hc (by norm_num) g.tail.pace.le
  have hv := (le_div_iff₀ (mul_pos g.tail.pace (g.tail.positive le_rfl))).mp hb
  linarith only [hv,mul_le_mul_of_nonneg_left hq (norm_nonneg (W-v • axis))]

lemma speed_norm : |‖W‖-v| ≤ 1/140 ∧ |‖W‖^2-v^2| ≤ 3/200 := by
  have hp := g.fast
  have h : |‖W‖-v| ≤ ‖W-v • axis‖ := by
    simpa only [norm_smul_of_nonneg (zero_le_one.trans hp),axis_norm,mul_one]
      using abs_norm_sub_norm_le W (v • axis)
  have he := (mul_le_mul_of_nonneg_left h (zero_le_one.trans hp)).trans (course g m)
  have hx : |‖W‖-v| ≤ 1/140 := by
    linarith only [he,mul_le_mul_of_nonneg_right hp (abs_nonneg (‖W‖-v))]
  refine ⟨hx,?_⟩
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (zero_le_one.trans hp))]
  have hi := (abs_le.mp hx).2
  nlinarith only [he,hx,mul_le_mul_of_nonneg_right hi (abs_nonneg (‖W‖-v))]

lemma line : ‖d-base‖ ≤ 1/1000 := by
  have h := le_of_tendsto ((m.tilt.inner.add_const base).norm)
    ((eventually_ge_atTop (0:ℝ)).mono fun _ ht => g.steady ht)
  rwa [←norm_neg,neg_add_rev,neg_neg,neg_add_eq_sub] at h

end Tidal.Average

end ThreeBody.Space
