module

public import ThreeBody.SpatialImprintDistance

/-! # An exact seven-number identification guaranteed in every eight-unit window after time one -/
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

open Endpoint.LimitCase
open Detection (rho)
open Ejection (separation)

/-- The constants in this bound come directly from the three rational
positions, velocities, masses and gravity. No orbit sample is used. -/
lemma example_radius (H : MaximalFlight system positions velocities D f) (hs : 1 ≤ s) :
    5/2 ≤ rho system f s := by
  refine distance_by H (tight H).1 H.flight.origin (by linarith : 0 ≤ s)
    (by norm_num : (0:ℝ) < 3/4) ?_ ?_
  · norm_num [Detection.gravity,system,Masses.total]
  rw [(Endpoint.LimitCase.start H).1]
  linarith only [hs]

theorem example_window (H : MaximalFlight system positions velocities D f) (hs : 1 ≤ s) :
    ∃ u ∈ Ioo s (s+8), lengthAt f u=0 ∧ Isolating system positions velocities D f u := by
  have hx {t : ℝ} (ht : 1 ≤ t) := safe_interval H (tight H).1 H.flight.origin
    (zero_le_one.trans ht)
  have hr (t : ℝ) (ht : t ∈ Icc s (s+8)) : 41/22 ≤ separation (f t) := by
    have hh := (hx (hs.trans ht.1)).2.1.clear
    rw [sizes.2.1] at hh
    have hi := example_radius H (hs.trans ht.1)
    change 5/2 ≤ Detection.outerRadius system (f t) at hi
    linarith only [hh,hi]
  obtain ⟨u,hu,hc⟩ := Ejection.Line.hit H aligned.1 aligned.2
    (by linarith : s < s+8) (hx hs).1 (hx (by linarith : 1 ≤ s+8)).1
    (d:=41/22) (B:=14/11) (k:=1/6) (by norm_num) hr
    (fun _ ht => (hx (hs.trans ht.1)).2.1.small) (by norm_num [gm,Detection.attraction,system])
    (by norm_num)
  have hg := collision_gap hc
  exact ⟨u,hu,hg,example_all H ((zero_lt_one.trans_le hs).trans hu.1) hg⟩

/-- Each of the seven-number readings below isolates the entire orbit.
The mass list, gravity, positions, velocities and domain of the competitor
are all free. The launch date and the time of observation are shared. -/
def Standalone (M : Masses) (P V : Triple3) (D : Set ℝ) (f : ℝ → Triple3) (s : ℝ) : Prop :=
  ∃ z : Imprint, z.read (inertiaAt M f) s ∧
    ∀ {N : Masses} {Q W : Triple3} {F : Set ℝ} {g : ℝ → Triple3},
      MaximalFlight N Q W F g →
      ((s∈F ∧ z.read (inertiaAt N g) s) ↔ SameOrbit M N P V Q W D F f g)

theorem Isolating.standalone (hs : Isolating M P V D f s) (H : MaximalFlight M P V D f) :
    Standalone M P V D f s := by
  obtain ⟨z,hz,hu⟩ := packet H hs.1 hs.2.1
  refine ⟨z,hz,?_⟩
  intro N Q W F g K
  rw [←hs.orbit H K]
  exact and_congr_right fun _ => ⟨fun h => ⟨z,hz,h⟩,by
    rintro ⟨w,hw,he⟩
    exact hu w hw ▸ he⟩

theorem seven_example :
    ∃ D f, MaximalFlight system positions velocities D f ∧ Outcome D f ∧
      (∀ t > 0, lengthAt f t=0 → Standalone system positions velocities D f t) ∧
      ∀ s ≥ 1, ∃ t ∈ Ioo s (s+8), lengthAt f t=0 ∧
        Standalone system positions velocities D f t := by
  obtain ⟨D,f,H,ho,_⟩ := identified_example
  refine ⟨D,f,H,ho,fun _ ht hc => (example_all H ht hc).standalone H,?_⟩
  intro s hs
  obtain ⟨t,ht,hc,h⟩ := example_window H hs
  exact ⟨t,ht,hc,h.standalone H⟩

end ThreeBody.Space.Tidal.LongRange.Impact
