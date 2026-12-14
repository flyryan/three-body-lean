module

public import ThreeBody.SpatialTidalExample
public import ThreeBody.SpaceFlyoutCriterion

/-! # An escaping system with the outer distance only three times the inner distance -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Tidal
open Burrau Flyout
variable {P Z : Triple3} {B C U W : E} {j v l : ℝ}

namespace Example
open Seven (vector)

def sample := test equal (L:=2) (v:=4) (j:=3/8) (by norm_num) (by norm_num) (by norm_num)

lemma sample_gap : sample.gap (sites 3) = 1 := by
  rw [sample,full_gap,(sizes 3 (by norm_num)).2]
  norm_num

theorem passes : sample.Check (sites 3) (velocities (9/8)) := by
  have hv := speed_eq (9/8) (by norm_num : (0:ℝ) < 3)
  refine ⟨by rw [sample_gap]; norm_num,by rw [hv]; norm_num,?_,?_,?_⟩
  · rw [Bounds.surplus,hv,sample_gap]
    norm_num [Masses.total,sample,test,equal]
  · rw [specific_eq _ (by norm_num),Bounds.tail,sample_gap]
    norm_num [sample,test,gm,equal,Bounds.work,Bounds.cap]
    have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    nlinarith only [hs]
  rw [spin_eq _ (by norm_num),Bounds.tail,sample_gap]
  norm_num [sample,test,equal,Bounds.torque]

theorem close_escape :
    ∃ D f, MaximalFlight equal (sites 3) (velocities (9/8)) D f ∧
    sample.Future f D 0 ∧ ∀ t ≥ 0,
      9/256 < ‖pair (f t)‖ ∧ ‖pair (f t)‖ < 2 ∧
      3 + 4*t ≤ ‖Flyout.offset equal (f t)‖ := by
  obtain ⟨D,f,H,he⟩ := passes.exists
  refine ⟨D,f,H,he,fun t ht => ⟨?_,(he.pair_bounds t ht).2,?_⟩⟩
  · have ha : sample.minimum = 9/256 := by
      norm_num [Bounds.minimum,sample,test,floorRadius,equal]
    rw [←ha]
    exact (he.pair_bounds t ht).1
  have hh := he.distance t ht
  rw [H.position,(sizes 3 (by norm_num)).2,sub_zero] at hh
  exact hh

/-- This short starting distance also fails the other test's aspect ratio,
irrespective of the chosen parameters. -/
theorem short_distance (s : ℝ) :
    ¬ Flyout.Criterion equal (sites 3) (velocities s) := by
  intro hc
  obtain ⟨ha,hb⟩ := sizes 3 (by norm_num)
  have hr := hc.aspect
  rw [ha,hb] at hr
  norm_num at hr

end Example

end Tidal

end ThreeBody.Space
