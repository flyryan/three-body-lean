module

public import ThreeBody.SpatialImprintTest
public import ThreeBody.SpatialEscapeEquality

/-! # A sign guarantee for every future contact from a launch inequality -/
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

open Endpoint (Border Band)
open Ejection (radialSpeed)
open Detection (rho)
variable {L T : ℝ}

lemma contact_budget (j : Site M e D f t)
    (hb : Band M L (f t))
    (he : e < outerMass M * Endpoint.score M L f t / 2) :
    internal M e f t < 0 := by
  have hv : radialSpeed M f t ^ 2 ≤ ‖deriv (jacobi M f) t‖^2 := by
    simpa only [radialSpeed,sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
      (Burrau.Early.projection _ (deriv (jacobi M f) t) j.radius_pos) 2
  have hs := mul_le_mul_of_nonneg_left hv (outer_pos M).le
  have hu : exterior M (f t) ≤
      outerMass M * Detection.gravity M * Endpoint.potential M (rho M f t) L :=
    mul_le_mul_of_nonneg_left hb.distances.1 (mul_pos (outer_pos M) (Detection.positive_gravity M)).le
  rw [internal,Site.inner_energy]
  rw [Endpoint.score,Endpoint.spare] at he
  linarith only [he,hu,hs]

/-- A certificate at T forces a nonzero slope and negative internal
energy at every later binary encounter, including the first one. -/
theorem after_border (H : MaximalFlight M P V D f)
    (hi : Border M (M.energyOf P V) L f T) (ht : T ∈ D) (hs : T < s)
    (hc : lengthAt f s=0) :
    s ∈ D ∧ 0 < deriv (inertiaAt M f) s ∧ internal M (M.energyOf P V) f s < 0 := by
  obtain ⟨hd,hg,hu,hv,hw⟩ := hi.later (Ejection.journey H) ht hs
  have j := Site.mk H.flight hd hc
  have hL : 0 < L := lt_of_le_of_lt (norm_nonneg _) hi.inside
  refine ⟨hd,?_,contact_budget j ⟨hg.le,hi.outside.trans hu⟩ ?_⟩
  · have hm : 0 < dilationAt M f s := by
      rw [j.dilation]
      exact mul_pos (mul_pos (outer_pos M) hv) j.radius_pos
    rw [dilationAt] at hm
    linarith only [hm]
  linarith only [hi.binding,div_pos (Endpoint.pair_pos M) hL,
    mul_lt_mul_of_pos_left hw (outer_pos M)]

end ThreeBody.Space.Tidal.LongRange.Impact
