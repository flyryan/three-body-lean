module

public import ThreeBody.WaveFiveDates
public import ThreeBody.SpaceFlyoutMomentsConsecutive

/-! # Collision velocities in the whole upper rectangle -/
@[expose] public section
open ThreeBody.Space ThreeBody.Space.Tidal.Shooting.Wave
open Sparse Numerical ThreeBody.Space.Tidal.Shooting.Reduce
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000
namespace ThreeBody.Space.Tidal.Shooting.Reduce.Five

open Slow Enclosures
variable {p k : ℝ}

open _root_.ThreeBody.Space.Tidal.Shooting.Moments
open Set

noncomputable def low : ℝ := -(18031526/10^13)
noncomputable def highK : ℝ := -(18031516/10^13)

/-- The velocity interval has width exactly one trillionth. -/
theorem levels (hp : 1 ≤ p) (hu : p ≤ 1+3/10^10) :
    ∃ m n, Levels (Curve.constant hp) low highK m n := by
  have h : Strip (Curve.constant hp) low highK := fun _ hk => band hp hu hk.1 hk.2
  exact h.consecutive (by norm_num [low,highK])

/-- The count is of distinct velocities leading to an actual future zero
of the pair distance. Both endpoints of the interval are included. -/
theorem count (hp : 1 ≤ p) (hu : p ≤ 1+3/10^10) :
    (collisionSet (fun _ => p) low highK).ncard = 21 ∨
    (collisionSet (fun _ => p) low highK).ncard = 22 := by
  obtain ⟨_,_,h⟩ := levels hp hu
  exact h.cardinal

end ThreeBody.Space.Tidal.Shooting.Reduce.Five
