module

public import ThreeBody.SpatialAxialExample

/-! # An identifying collision in every interval of length four thirds -/
@[expose] public section
noncomputable section
open ThreeBody.Release
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact

open BoundedPair (Outcome)
open Inertia

variable {M N : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {t s a b c r : ℝ} {n : ℕ}

open Congruence
open Ejection.Cycle (labels masses)
variable {p : ℝ → ℝ} {u : ℝ}
open scoped RealInnerProductSpace
open Ejection (jacobi)
open Flyout (outerMass outer_pos)
open BoundedPair (lengthAt)
variable {x y d A B w : E} {e h ι : ℝ}
open Flyout (left right innerMass)
open BoundedPair (binding)

namespace Axial.Trial

open Ejection (separation)
open Detection (rho)
open Endpoint (heavy)

lemma distance (H : MaximalFlight system positions velocities D f) (hs : 0 ≤ s) :
    7/2 ≤ separation (f s) := by
  have hi : 40/9 ≤ rho system f s := by
    apply distance_by H (certified H) H.flight.origin hs zero_lt_one
    · norm_num [Detection.gravity,Masses.total,system]
    rw [(start H).1]
    linarith
  have hh := (safe_interval H (certified H) H.flight.origin hs).2.1.clear
  have hm : heavy system=5/9 := by norm_num [heavy,left,right,system]
  rw [hm] at hh
  change 40/9 ≤ Detection.outerRadius system (f s) at hi
  linarith only [hh,hi]

theorem window (H : MaximalFlight system positions velocities D f) (hs : 0 ≤ s) :
    ∃ t ∈ Ioo s (s+4/3), lengthAt f t=0 ∧ EightAlone system positions velocities D f t := by
  have hh {u : ℝ} (hu : 0 ≤ u) := safe_interval H (certified H) H.flight.origin hu
  obtain ⟨u,hu,hc⟩ := Ejection.Line.hit H aligned.1 aligned.2
    (by linarith : s < s+4/3) (hh hs).1 (hh (by linarith : 0 ≤ s+4/3)).1
    (d:=7/2) (B:=6/5) (k:=11/2) (by norm_num) (fun _ ht => distance H (hs.trans ht.1))
    (fun _ ht => (hh (hs.trans ht.1)).2.1.small)
    (by norm_num [gm,Detection.attraction,system]) (by norm_num)
  have hg := collision_gap hc
  exact ⟨u,hu,hg,future H (hs.trans_lt hu.1) hg⟩

/-- All masses different. Starting at time zero, every open interval
of length 4/3 contains a collision that identifies the whole orbit.
No mass, energy, gravity or launch geometry is supplied to the rival. -/
theorem eight_example :
    ∃ D f, MaximalFlight system positions velocities D f ∧ Outcome D f ∧
      (∀ t > 0, lengthAt f t=0 → EightAlone system positions velocities D f t) ∧
      ∀ s ≥ 0, ∃ t ∈ Ioo s (s+4/3), lengthAt f t=0 ∧
        EightAlone system positions velocities D f t := by
  obtain ⟨D,f,H⟩ := spatial system positions velocities ordinary
  exact ⟨D,f,H,(certified H).outcome (Ejection.journey H) H.flight.origin,
    fun _ ht hc => future H ht hc,fun _ hs => window H hs⟩

end Axial.Trial

end ThreeBody.Space.Tidal.LongRange.Impact
