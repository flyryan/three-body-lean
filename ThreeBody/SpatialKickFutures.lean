module

public import ThreeBody.SpatialKickOpen

/-! # The exact collision verdict for the perturbed motions -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Retune
open Burrau
open Flyout (innerMass outerMass inner_pos outer_pos)
open Shooting.Inclined (total angular_vector)
open BoundedPair (Trial Outcome)
open LongRange (Contacts RepeatTest moment_scale moment_add moment_self)
open Average (area_right)
variable {M : Masses} {Q V P Z : Triple3} {x y u v w z a b d c : E}
  {p q t s r ε α β : ℝ} {D : Set ℝ} {f : ℝ → Triple3}

open LongRange (shocks)

theorem Ready.physical (h : Ready M Q V) (ho : Sundman.ordinary Q)
    (H : MaximalFlight M Q V D f) : Outcome D f := by
  apply (BoundedPair.trial_iff (Ejection.journey H)).mpr
  exact ⟨0,H.flight.origin,by rw [H.position]; exact ho,
    by rw [H.position,H.velocity.deriv]; exact h⟩

theorem Ready.infinite (h : Ready M Q V) (ho : Sundman.ordinary Q)
    (H : MaximalFlight M Q V D f) : (shocks f).Infinite ↔ RepeatTest M Q V := by
  have he := h.physical ho H
  constructor
  · intro hi
    by_contra hn
    exact hi (LongRange.shocks_finite H (LongRange.complete_future H he.1)
      (LongRange.initial_apart H he ho hn))
  exact fun hx => ((LongRange.initial H he ho).mpr hx).infinite

/-- Both existence and the conclusion for an arbitrary maximal flight. -/
def Fate (M : Masses) (Q V : Triple3) (test : Prop) :=
  (∃ D f, MaximalFlight M Q V D f) ∧
  ∀ D f, MaximalFlight M Q V D f →
    Ici 0 ⊆ D ∧ Outcome D f ∧ ((shocks f).Infinite ↔ test)

theorem changes (ho : Sundman.ordinary Q) (hr : RepeatTest M Q V)
    (g : Directions M Q V) (hc : Ready M Q (g.launch t)) :
    Fate M Q (g.launch t) (t = 0) := by
  refine ⟨spatial M _ _ ho,fun D f H => ?_⟩
  have he := hc.physical ho H
  refine ⟨LongRange.complete_future H he.1,he,(hc.infinite ho H).trans ?_⟩
  constructor
  · intro hu
    by_contra hn
    exact g.crossed hr.1 hn hu.1
  rintro rfl
  rwa [g.original]

end Tidal.Retune

end ThreeBody.Space
