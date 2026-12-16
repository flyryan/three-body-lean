module

public import ThreeBody.SpatialAxialRatio
public import ThreeBody.SpatialAxialCurvature

/-! # Recovering the mass list from one signed measurement -/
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

open ThreeBody.Relabel (reverse)

/-- Conditions on the true motion only. The velocity of the third
body need not point along the line of the contact. -/
structure AxialEvent (M : Masses) (P V : Triple3) (D : Set ℝ) (f : ℝ → Triple3)
    (s : ℝ) (d : E) : Prop extends Sight M (M.energyOf P V) D f s d where
  axis : aspect (jacobi M f s) d=2
  moving : deriv (inertiaAt M f) s ≠ 0
  allowed : Axial.Allowed M
  sign : Decisive (inertiaAt M f) s (signature M) (internal M (M.energyOf P V) f s)
    (√(marker M)) (spinSquare M P V) ∨ internal M (M.energyOf P V) f s=0

namespace AxialEvent
variable (j : AxialEvent M P V D f s d)
include j

theorem mass_list (k : Sight N (N.energyOf Q W) F g t w)
    (H : MaximalFlight M P V D f) (K : MaximalFlight N Q W F g)
    (mt : Eight (inertiaAt M f) s (inertiaAt N g) t)
    (hg : M.G=N.G) :
    (M=N ∨ M=reverse N) ∧ N.energyOf Q W=M.energyOf P V ∧
      spinSquare N Q W=spinSquare M P V ∧ aspect (jacobi N g t) w=2 := by
  have hj := j.fingerprint H
  have hk := mt.seven.symm.fingerprint (k.fingerprint K)
  have hs := (hj.fit.magnitude hk.fit).1
  have hc := hj.marker_eq hk j.moving
  have hi : internal N (N.energyOf Q W) g t=internal M (M.energyOf P V) f s ∧
      N.energyOf Q W=M.energyOf P V ∧ spinSquare N Q W=spinSquare M P V ∧
      contrast M (aspect (jacobi M f s) d)=contrast N (aspect (jacobi N g t) w) := by
    rcases j.sign with hr|hr
    · exact hj.resolve hk j.moving (sq_nonneg _) hr
    rcases hj.info hk j.moving with h|⟨ha,hb,hc',_⟩
    · exact h
    have hx : internal N (N.energyOf Q W) g t=internal M (M.energyOf P V) f s := by
      simpa only [hr,neg_zero] using ha
    rw [hr,zero_div,sub_zero] at hb
    rw [hr,mul_zero,zero_mul,zero_div,add_zero] at hc'
    exact ⟨hx,hb,hc',hj.contrast_eq hk j.moving hx⟩
  obtain ⟨h₁,he,hv,ha⟩ := hi
  have hx := mt.direction_data j.toSight k H K hs hc hv h₁ ha
  have hr := Axial.ratio_unique j.allowed hs hc j.axis hk.bounds.2 ha hx
  have hm := recover_mass_ratio (r:=1) ⟨one_pos,by simp [hg]⟩ hc hs hr
  refine ⟨order_pair (same_scale.mp hm) hg,he,hv,?_⟩
  have hn := ratio_pos N
  rw [j.axis,contrast,contrast,hr] at ha
  exact (div_left_inj₀ (by positivity : 1+ratioOf N≠0)).mp ha.symm

end AxialEvent

end ThreeBody.Space.Tidal.LongRange.Impact
