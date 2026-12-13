module

public import ThreeBody.ExactRay
public import ThreeBody.ExactExamples

/-! # Real-parameter exclusions on a scalene unequal-mass example -/
@[expose] public section
namespace ThreeBody.Exact.Examples
open Sundman
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem doubled_answer : uneven.resolve triangle17 (closing 1) = .noDirect .shapeSpeed := by
  decide +kernel

theorem doubled :
    ¬uneven.Direct triangle17 (closing 1) ∧
    ∀ b, ∃ V, uneven.launches triangle17 b
      (uneven.real.energyOf (embed triangle17) (embed (closing 1))) = {V} := by
  have hh := uneven.resolve_correct triangle17 (closing 1)
  rw [doubled_answer] at hh
  exact ⟨hh,one_remains.2⟩

theorem unresolved :
    uneven.resolve triangle17 (closing 2) = .undecided ∧
    uneven.count triangle17 (closing 2) = .one := by decide +kernel

/-- These are endpoints of exclusions, not observed collision speeds. -/
def low : ℚ := 1146420606783/10^12
def high : ℚ := 7726643608454/10^12

theorem checks_low : uneven.lowerCheck triangle17 (scale (closing 1) low) = true := by
  decide +kernel

theorem checks_high : uneven.upperCheck triangle17 (scale (closing 1) high) = true := by
  decide +kernel

theorem neighboring_checks :
    uneven.lowerCheck triangle17 (scale (closing 1) (low+1/10^12)) = false ∧
    uneven.upperCheck triangle17 (scale (closing 1) (high-1/10^12)) = false := by
  decide +kernel

/-- No direct collapse at any real multiplier below the lower endpoint,
including reversal or relative rest. -/
theorem no_direct_low {s : ℝ} (hs : s ≤ (low:ℝ)) (b : Space 2) (t : ℝ) :
    ¬Collapse uneven.real (embed triangle17) b t (s • embed (closing 1)) :=
  uneven.below_endpoint (by norm_num [low]) checks_low hs b t

/-- The upper exclusion also covers the admissible earlier lineups
and two-body collisions. -/
theorem no_total_high {s : ℝ} (hs : (high:ℝ) ≤ s) :
    ¬EventuallyCollides uneven.real (embed triangle17) (s • embed (closing 1)) :=
  uneven.above_endpoint (by norm_num [high]) checks_high hs

theorem window {s t : ℝ} {b : Space 2}
    (h : Collapse uneven.real (embed triangle17) b t (s • embed (closing 1))) :
    (low:ℝ) < s ∧ s < (high:ℝ) :=
  ⟨lt_of_not_ge fun hs => no_direct_low hs b t h,
    lt_of_not_ge fun hs => no_total_high hs (of_direct h)⟩

end ThreeBody.Exact.Examples
