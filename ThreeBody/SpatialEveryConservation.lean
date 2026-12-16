module

public import ThreeBody.SpatialEveryRadial

/-! # Equal energy and angular momentum determine the energy split even at zero slope -/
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

lemma Eight.pieces (mt : Eight (inertiaAt M f) s (inertiaAt N g) t)
    (j : Sight M e D f s d) (k : Sight N e F g t w)
    (H : MaximalFlight M P V D f) (K : MaximalFlight N Q W F g)
    (hs : spinSquare M P V=spinSquare N Q W) :
    Impact.exterior M (f s)=Impact.exterior N (g t) ∧
    internal M e f s=internal N e g t ∧
    tide M (jacobi M f s) d=tide N (jacobi N g t) w := by
  have hd : dilationAt M f s=dilationAt N g t := by rw [dilationAt,dilationAt,mt.seven.rate]
  have hh : outerMass M * ‖deriv (jacobi M f) s‖^2 =
      outerMass N * ‖deriv (jacobi N g) t‖^2 := by
    apply mul_left_cancel₀ (show 0 < inertiaAt M f s from j.law.apart).ne'
    rw [j.speed_id H,hd,hs,mt.seven.size,k.speed_id K]
  obtain ⟨z,b,hp,hq⟩ := mt
  have h₁ := j.six.unique hp.2.2
  have h₂ := hq.2.2.unique k.six
  have ha := h₁.1.trans h₂.1
  have hb := h₁.2.1.trans h₂.2.1
  have hc := h₁.2.2.2.2.1.trans h₂.2.2.2.2.1
  have hu : Impact.exterior M (f s)=Impact.exterior N (g t) := by
    rw [finite,finite,Site.inner_energy,Site.inner_energy,exteriorDatum,exteriorDatum,hh] at hb
    linarith only [hb]
  have hi : internal M e f s=internal N e g t := by
    rw [internal,internal,Site.inner_energy,Site.inner_energy,hu,hh]
  rw [tidalCoeff,tidalCoeff,ha,hi] at hc
  exact ⟨hu,hi,mul_left_cancel₀ (mul_pos (by norm_num : (0:ℝ)<6) (sig_pos N)).ne'
    (sub_left_inj.mp hc)⟩

/-- With zero angular momentum and common total energy, the next
measurement cannot distinguish two contacts that agree on the first
eight. There is no mass, orientation, slope or escape restriction. -/
theorem Eight.spin_free (mt : Eight (inertiaAt M f) s (inertiaAt N g) t)
    (j : Sight M e D f s d) (k : Sight N e F g t w)
    (H : MaximalFlight M P V D f) (K : MaximalFlight N Q W F g)
    (hm : spinSquare M P V=0) (hn : spinSquare N Q W=0) :
    Nine (inertiaAt M f) s (inertiaAt N g) t := by
  have ht := (mt.pieces j k H K (hm.trans hn.symm)).2.2
  have hd : dilationAt M f s=dilationAt N g t := by rw [dilationAt,dilationAt,mt.seven.rate]
  apply mt.upgrade j k
  rw [j.spin_free_rate H hm,k.spin_free_rate K hn,ht,mt.seven.size,hd]

end ThreeBody.Space.Tidal.LongRange.Impact
