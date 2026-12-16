module

public import ThreeBody.SpatialImprintAxis

/-! # A finite deadline for crossing a prescribed radius from the escape test alone -/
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

open Endpoint (Band Border heavy)
open Detection (rho)
open Ejection (radialSpeed)
variable {L R T v : ℝ}

lemma speed_inside (hb : Band M L (f t)) (hr : rho M f t ≤ R)
    (hs : 0 ≤ Endpoint.score M L f t) (hp : 0 < radialSpeed M f t)
    (hv : 0 < v) (hk : v^2*R ≤ 2*Detection.gravity M) :
    v ≤ radialSpeed M f t := by
  have hx : 0 < rho M f t := hb.radius
  have hd : 1/rho M f t ≤ Endpoint.potential M (rho M f t) L := by
    have hg := Endpoint.cheaper (l:=0) (le_refl _) hb.nonneg hb.outside
    have hu := (le_of_mul_le_mul_left hg (Endpoint.scale_pos M))
    simpa only [Endpoint.potential,Endpoint.work,mul_zero,sub_zero,add_zero,←add_div,
      Endpoint.weights,Detection.outerRadius,rho] using hu
  have hi := mul_le_mul_of_nonneg_left hd (mul_pos two_pos (Detection.positive_gravity M)).le
  have hj := (le_div_iff₀ hx).mpr ((mul_le_mul_of_nonneg_left hr (sq_nonneg v)).trans hk)
  rw [mul_one_div] at hi
  rw [Endpoint.score,Endpoint.spare] at hs
  exact (sq_le_sq₀ hv.le hp.le).mp (hj.trans (hi.trans (sub_nonneg.mp hs)))

lemma safe_interval (H : MaximalFlight M P V D f)
    (hi : Border M (M.energyOf P V) L f T) (ht : T ∈ D) (hu : T ≤ t) :
    t ∈ D ∧ Band M L (f t) ∧ 0 < radialSpeed M f t ∧ 0 ≤ Endpoint.score M L f t := by
  rcases hu.eq_or_lt with rfl|hu
  · exact ⟨ht,hi.band,hi.out,hi.fast⟩
  obtain ⟨hd,hg,hr,hv,hw⟩ := hi.later (Ejection.journey H) ht hu
  exact ⟨hd,⟨hg.le,hi.outside.trans hr⟩,hv,hi.fast.trans hw.le⟩

/-- A finite time to any prescribed distance R using only the launch.
This includes the limiting case of zero speed surplus. -/
theorem distance_by (H : MaximalFlight M P V D f)
    (hi : Border M (M.energyOf P V) L f T) (ht : T ∈ D) (hu : T ≤ t)
    (hv : 0 < v) (hk : v^2*R ≤ 2*Detection.gravity M)
    (he : R ≤ rho M f T + v*(t-T)) : R ≤ rho M f t := by
  by_contra! hx
  have step {s : ℝ} (hs : T ≤ s) := safe_interval H hi ht hs
  have narrow {s : ℝ} (hs : s ∈ Icc T t) : rho M f s ≤ R := by
    apply le_trans _ hx.le
    apply Burrau.increase hs.2
    intro u hu
    obtain ⟨hd,hb,hv,_⟩ := step (hs.1.trans hu.1)
    exact ⟨_,hb.distance_rate (H.flight.laws _ hd),hv.le⟩
  have hh := Burrau.increase (p₀:=fun s => rho M f s - v*s) hu fun s hs => by
    obtain ⟨hd,hb,hp,hg⟩ := step hs.1
    refine ⟨_,(hb.distance_rate (H.flight.laws _ hd)).sub ((hasDerivAt_id' s).const_mul v),?_⟩
    rw [mul_one]
    exact sub_nonneg.mpr (speed_inside hb (narrow hs) hg hp hv hk)
  linarith only [hh,he,hx]

end ThreeBody.Space.Tidal.LongRange.Impact
