module

public import ThreeBody.SpatialSampleRates

/-! # An exact criterion for every real error exponent -/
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
variable {x y d A w : E} {e ι : ℝ}
open Flyout (innerMass left right)
open BoundedPair (binding)
open Axial
open Multipole
variable {v z : ℝ}
open Flyout (inner_pos left_pos right_pos)
open RadialPhase (instant)

variable {q L U K₀ T ξ θ α β γ R S : ℝ} {C : Masses}

namespace ContactSeries.Lift
variable {i : Data} {ℓ k G : ℝ}
open Shooting.Inclined (total vector_eq angular_vector)
open Double (Trial)


namespace Sample
open Weighed Measurement
variable {X Y Z : Trial t} {r₀ : Prior} {m : ℕ}

lemma needs (h : Reliable X r₀ α) (ha : α < ((m+1:ℕ):ℝ)/3) :
    Decides X r₀ m := by
  obtain ⟨c,hc,h⟩ := h
  intro Y Z hy hz hd
  obtain ⟨s,⟨_,hh⟩,hv,hs⟩ := (h.and (((disappear hd ha).eventually
    (gt_mem_nhds hc)).and self_mem_nhdsWithin)).exists
  have hp := abs_pos.mpr (sub_ne_zero.mpr (show s≠t from hs))
  exact hh (Z.size s) _ _ hy hz ((div_lt_iff₀ (Real.rpow_pos_of_pos hp _)).mp hv).le
    (by rw [sub_self,abs_zero]; exact (mul_pos hc (Real.rpow_pos_of_pos hp _)).le)

/-- Radius and multiplier can depend on the data. Once set they work
at every sufficiently close date, on either side, for every candidate. -/
theorem criterion (hx : r₀.compatible X) (ha : 0≤α) :
    Reliable X r₀ α ↔ Decides X r₀ ⌊3*α⌋₊ := by
  constructor
  · intro h
    apply needs h
    push_cast
    linarith only [Nat.lt_floor_add_one (3*α)]
  intro hd
  obtain ⟨_,hc,h⟩ := suffice hx hd
  exact sufficient h hc (by linarith only [Nat.floor_le (show 0≤3*α by positivity)])

lemma from_order (hm : Resolution.Suffices X.mass m) : Decides X r₀ m := by
  intro Y Z hy hz hd
  have H := Y.valid
  have K := Z.valid
  unfold Double.Trial.agrees Double.Trial.size at hd
  rw [hy.1] at H
  rw [hz.1] at K
  rw [hy.1,hz.1] at hd
  exact (hm H Y.inside hy.2.1.1 K).mp ⟨Z.inside,hd⟩

/-- Applies to all five reading schedules, with or without supplementary
conservation laws, for every list of positive masses and gravity. -/
theorem one_more (hx : r₀.compatible X) : Reliable X r₀ (20/3) := by
  obtain ⟨_,hc,h⟩ := suffice hx (from_order (Resolution.suffices_of_twenty _ le_rfl))
  exact sufficient h hc (by norm_num)

end Sample
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
