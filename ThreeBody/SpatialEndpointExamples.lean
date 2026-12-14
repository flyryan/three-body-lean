module

public import ThreeBody.SpatialEndpointScalene

/-! # The same rational deadline, different physical outcomes -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Enclosures.TimeExamples
set_option maxHeartbeats 4000000

theorem same_instant :
    sameDate.outcome date_valid = .beyond ∧
    parabolic.outcome parabolic_valid = .impact ∧
    parabolic.parabolicDate parabolic_valid = 2/3 ∧
    (parabolic.parameters parabolic_valid).energy parabolic.X parabolic.V = .eq := by
  rw [Problem.outcome,Problem.outcome,Problem.staticFuture,Problem.staticFuture,
    show sameDate.spin date_valid = false from scalene_spin _ _ _ date_valid,
    show parabolic.spin parabolic_valid = false from no_spin _ _ _ _ parabolic_valid]
  decide +kernel

theorem through_date {D : Set ℝ} {f : ℝ → Triple3} (H : sameDate.Flight date_valid D f) :
    (2:ℝ)/3 ∈ D ∧ ∃ t ∈ D, (2:ℝ)/3 < t := by
  obtain ⟨ht,hg⟩ := (sameDate.beyond_iff date_valid H).mp same_instant.1
  have he := (sameDate.zero_energy date_valid).mp free_data.1
  have hh := (sameDate.beyond_ok date_valid H same_instant.1).2
  rw [sameDate.rational_date date_valid he ht,free_data.2.2.2] at hg hh
  push_cast at hg hh
  exact ⟨hg,hh⟩

theorem ends_at_date {D : Set ℝ} {f : ℝ → Triple3} (H : parabolic.Flight parabolic_valid D f) :
    D = Iio ((2:ℝ)/3) := by
  have he := (parabolic.zero_energy parabolic_valid).mp same_instant.2.2.2
  rw [parabolic.impact_zero parabolic_valid H he same_instant.2.1,same_instant.2.2.1]
  norm_num

theorem incoming_verdict : inward.outcome inward_valid = .impact := by
  rw [Problem.outcome,Problem.staticFuture,
    show inward.spin inward_valid = false from no_spin _ _ _ _ inward_valid]
  decide +kernel

theorem incoming_domain {D : Set ℝ} {f : ℝ → Triple3} (H : inward.Flight inward_valid D f) :
    D = Iio (inward.firstDate inward_valid) := by
  rw [inward.impact_domain inward_valid H incoming_verdict,ite_eq_right]
  rw [←inward.energy_sign inward_valid]
  decide +kernel

end Enclosures.TimeExamples

end ThreeBody.Space
