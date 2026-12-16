module

public import ThreeBody.SpatialTurningCubic

/-! # Uniform finite bound for the two gravitational strengths -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact
open Polynomial
namespace Turning

variable {l c d e k f g r : ℝ}

theorem vanishing_quadrupole (hl : l≠0) (d e k f : ℝ) :
    Limits (fun z : ℝ × ℝ => Candidate l 0 d e k f z.1 z.2) 24 := by
  by_cases h : d≠0 ∨ k≠0
  · exact Zero.regular hl h e f
  push Not at h
  obtain ⟨rfl,rfl⟩ := h
  exact (Zero.singular hl e f).weaken (by decide) (fun _ hp => hp)

theorem strengths (hl : l≠0) (c d e k f : ℝ) :
    Limits (fun z : ℝ × ℝ => Candidate l c d e k f z.1 z.2) 60 := by
  by_cases hc : c=0
  · subst c
    exact (vanishing_quadrupole hl d e k f).weaken (by decide) (fun _ hp => hp)
  exact Shape.count hl hc d e k f

end Turning
end ThreeBody.Space.Tidal.LongRange.Impact
