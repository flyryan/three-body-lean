module

public import ThreeBody.SpatialKickArc
public import ThreeBody.SpaceFlyoutCoulombInfinite

/-! # The perturbation exists at arbitrarily late snapshots of every recurrent escape -/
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

/-- No sign test need be assumed at the original time. Every sufficiently
late ordinary observation of a recurrent escape admits the whole arc. -/
theorem eventually_arc (H : MaximalFlight M Q V D f) (ho : Sundman.ordinary Q)
    (he : Ejection.Ejected D f) (hi : (shocks f).Infinite) :
    ∀ᶠ t in atTop, t ∈ D ∧
      (Sundman.ordinary (f t) → Arc M (f t) (deriv f t)) := by
  have h := Ejection.journey H
  obtain ⟨hb,hr⟩ := (LongRange.infinite_iff H he ho).mp hi
  have hc := (LongRange.initial H hb ho).mpr hr
  filter_upwards [(BoundedPair.eventual_iff h).mp hb] with t ht
  refine ⟨ht.1,fun ht' => arc ht' ?_
    ((LongRange.finite_iff ht').mp ((LongRange.snapshot_iff h hb ht.1 ht').mp hc))⟩
  have hp := h.laws t ht.1
  have hE := (hp.regular ht').1
  rw [Ready,hE]
  exact (BoundedPair.trial_signal hp ht').mpr ht.2

theorem arbitrarily_late (H : MaximalFlight M Q V D f) (ho : Sundman.ordinary Q)
    (he : Ejection.Ejected D f) (hi : (shocks f).Infinite) (T : ℝ) :
    ∃ t > T, t ∈ D ∧ Sundman.ordinary (f t) ∧ Arc M (f t) (deriv f t) := by
  obtain ⟨S,hS⟩ := eventually_atTop.1 (eventually_arc H ho he hi)
  let u := max S T
  have hu : u ∈ D := (hS u (le_max_left _ _)).1
  have hi := (H.flight.laws u hu).isolated
  have hsub : Ioi u ⊆ ({u} : Set ℝ)ᶜ := fun _ ht => ne_of_gt ht
  obtain ⟨t,ht,ht'⟩ := (eventually_mem_nhdsWithin.and
    (hi.filter_mono (nhdsWithin_mono u hsub))).exists
  have hs := hS t ((le_max_left S T).trans (le_of_lt ht))
  exact ⟨t,(le_max_right S T).trans_lt ht,hs.1,ht',hs.2 ht'⟩

end Tidal.Retune

end ThreeBody.Space
