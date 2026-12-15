module

public import ThreeBody.SpaceFlyoutTuneWarm
public import ThreeBody.SpaceFlyoutReserveOrVisits

/-! # Exactly one sideways launch has arbitrarily small late separations -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Shooting.Slow
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt clearance turn Floor)
open RadialPhase (Leg Frequency Clock lenz pairing instant)
open Tilt (mass initial axis base normal)
variable {D D' : Set ℝ} {Q V P Z : Triple3} {f g : ℝ → Triple3}
  {x y w W U A B C : E} {L v l h θ : ℝ} {p q : ℝ}

namespace Trial
variable (H : Trial p k D f)
include H

lemma zero_iff : target p k = 0 ↔ ¬ Floor f := by
  rw [H.tail.outcome.floor_iff (M:=mass),H.tail.outcome.singular_iff (Ejection.journey H.run),
    H.hit_iff]
  exact ⟨fun h => ⟨h,H.tail.quartic H.run.flight h⟩,fun h => h.1⟩

lemma selected_iff : selects p k ↔ ¬ Floor f := by
  rw [←H.zero_iff]
  refine ⟨fun h => h.target_eq,fun h => ?_⟩
  have hh := H.initial_error
  rw [h,zero_sub,abs_neg] at hh
  exact (selected H.fast (hh.trans_lt (by norm_num))).mpr h

lemma norm_spin (ht : 0 ≤ t) : ‖BoundedPair.turn f t‖ = |signed f t| :=
  turn_norm H.run Tilt.flat (Tilt.flat_velocity _ _) (H.tail.future ht)

theorem changed (h : selects p l) : Floor f ↔ k ≠ l := by
  rw [←not_iff_not,not_not,←H.selected_iff]
  exact ⟨fun hh => (at_speed H.fast).unique hh h,by rintro rfl; exact h⟩

end Trial

end Tidal.Shooting.Slow

end ThreeBody.Space
