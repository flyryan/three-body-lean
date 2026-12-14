module

public import ThreeBody.SpatialEndpointRational
public import ThreeBody.SpatialPositiveAnswer

/-! # Position requests on either side of the parabolic endpoint -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Enclosures.Problem
open Horizon.PositiveTime
variable (d : Problem) (h : d.Valid) {D : Set ℝ} {f : ℝ → Triple3}
  {T ε : ℚ} {bits limit : ℕ}

/-- Additional time test from the initial snapshot only. A negative answer
means inconclusive. The arrival instant itself needs a separate check. -/
def dateSafe (T : ℚ) := decide (0 ≤ T) &&
  (d.staticFuture h || (decide ((d.parameters h).energy d.X d.V = .eq) &&
   (decide (T < d.parabolicDate h) ||
    (decide (T = d.parabolicDate h) && decide (d.outcome h = .beyond)))))

theorem dateSafe_ok (H : d.Flight h D f) (ht : d.dateSafe h T = true) :
    (T:ℝ) ∈ D := by
  rw [dateSafe,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at ht
  obtain ⟨ht,hu⟩ := ht
  have hn : 0 ≤ (T:ℝ) := by exact_mod_cast ht
  cases hg : d.staticFuture h
  · rw [hg,or_iff_right Bool.false_ne_true,Bool.and_eq_true,decide_eq_true_eq,d.zero_energy h,
      Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at hu
    obtain ⟨he,hu⟩ := hu
    have hh := d.zero_cut h H he hg
    rcases hu with hc|⟨rfl,hc⟩
    · by_cases hs : d.outcome h = .impact
      · rw [d.impact_zero h H he hs,mem_Iio]
        exact_mod_cast hc
      have hl := not_not.mp (mt hh.2.1.mpr hs)
      exact H.flight.interval.Icc_subset H.flight.origin hl ⟨hn,by exact_mod_cast hc.le⟩
    exact hh.2.2.mp hc
  exact d.staticFuture_ok h H hg hn

/-- Combined test for a position query. The older estimates also
apply in the negative direction of time. -/
def supported (T : ℚ) (bits : ℕ) := d.advanced h T bits || d.dateSafe h T

theorem supported_ok (H : d.Flight h D f) (ht : d.supported h T bits = true) :
    (T:ℝ) ∈ D := by
  rw [supported,Bool.or_eq_true] at ht
  exact ht.elim (d.advanced_time h H) (d.dateSafe_ok h H)

end Enclosures.Problem

end ThreeBody.Space
