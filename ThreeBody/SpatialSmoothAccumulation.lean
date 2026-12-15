module

public import ThreeBody.SpatialSmoothDerivative

/-! # The exact accumulation constant in the original launch variable -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Variation

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {x y v : X} {w η ε δ B K L M R : ℝ} {F : X → X} {z : ℝ → ℝ → X}
  {k l b T s t : ℝ}
open Burrau (moment)
open Tilt (mass axis base normal)
open RadialPhase (reaction)
variable {p q r a : ℝ} {φ : ℝ → ℝ}

variable (H : Curve φ)
include H

lemma launch_secants (hv : ContDiffAt ℝ 1 φ H.tuned) :
    Tendsto (fun n => H.finalSpin n / (H.contact n-H.tuned)) atTop
      (𝓝 (deriv (finalSpin φ) H.tuned)) := by
  have ht : Tendsto H.contact atTop (𝓝[≠] H.tuned) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨H.accumulates,Eventually.of_forall fun n => (H.above n).ne'⟩
  have hh := strict.mp (derivative H H.aims.small hv)
  refine (hh.comp ((of_fixed _).comp ht)).congr fun n => ?_
  change (H.contact n-H.tuned)⁻¹ • (H.finalSpin n-target (φ H.tuned) H.tuned) = _
  rw [H.result.2,sub_zero,smul_eq_mul,inv_mul_eq_div]

theorem exact_constant (hv : ContDiffAt ℝ 1 φ H.tuned) :
    ∃ c > 0, Tendsto (fun n : ℕ => ((n:ℝ)+1)^2*(H.contact n-H.tuned)) atTop (𝓝 c) := by
  obtain ⟨a,ha,hh⟩ := H.coefficient
  have hd := lt_of_lt_of_le (by norm_num : (0:ℝ) < 159/160)
    (positive_response H H.aims.small hv).1
  refine ⟨a/deriv (finalSpin φ) H.tuned,by positivity,?_⟩
  refine (hh.div (launch_secants H hv) hd.ne').congr fun n => ?_
  have ht := H.limit.larger (H.index n).1 H.result.1 (H.above n)
  rw [H.result.2] at ht
  have hs : 0 < H.finalSpin n := ht
  have hp := sub_pos.mpr (H.above n)
  change ((n:ℝ)+1)^2 * H.finalSpin n / (H.finalSpin n / (H.contact n-H.tuned)) = _
  field_simp

/-- The derivative converts the final-spin coefficient to the original
sideways launch velocity. The period and the minimum coefficient refer
to the tuned orbit, which is collision-free. -/
theorem calibrated (hv : ContDiffAt ℝ 1 φ H.tuned) (G : Sweep (φ H.tuned) H.tuned)
    (hr : Average.Realization (φ H.tuned) H.tuned e G.D G.f L) :
    ∃ P > 0, Tendsto (fun n => G.date n/((n:ℝ)+1)) atTop (𝓝 P) ∧
      Tendsto (fun n : ℕ => ((n:ℝ)+1)^2*(H.contact n-H.tuned)) atTop
        (𝓝 (2*√L/P^2/deriv (finalSpin φ) H.tuned)) := by
  obtain ⟨P,hp,he,hs⟩ := H.limiting_period G hr
  have hd := lt_of_lt_of_le (by norm_num : (0:ℝ) < 159/160)
    (positive_response H H.aims.small hv).1
  obtain ⟨c,hc,ht⟩ := exact_constant H hv
  have hh := ht.mul (launch_secants H hv)
  have ha : Tendsto (fun n : ℕ => ((n:ℝ)+1)^2*H.finalSpin n) atTop
      (𝓝 (c*deriv (finalSpin φ) H.tuned)) := by
    refine hh.congr fun n => ?_
    have hx := sub_pos.mpr (H.above n)
    change ((n:ℝ)+1)^2*(H.contact n-H.tuned)*(H.finalSpin n/(H.contact n-H.tuned)) = _
    field_simp
  refine ⟨P,hp,he,?_⟩
  rw [←tendsto_nhds_unique ha hs, mul_div_cancel_right₀ _ hd.ne']
  exact ht

end Tidal.Shooting.Slow.Variation

end ThreeBody.Space
