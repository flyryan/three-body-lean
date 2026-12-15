module

public import ThreeBody.SpatialShearPericenter

/-! # Two incompatible collision histories on one level of the invariants -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shear
open Burrau
open Flyout (innerMass outerMass inner_pos outer_pos)
open Shooting.Inclined (total angular_vector)
open BoundedPair (Tail Trial Outcome turn lengthAt clearance)
open Ejection (jacobi separation radialSpeed)
open Detection (innerRadius rho)
open RadialPhase (Leg lenz reaction response)
open LongRange (Contacts RepeatTest moment_scale moment_add moment_self)
open Average (area_right)
open Beyond (combined ratio outer)
variable {M : Masses} {Q V P Z : Triple3} {X Y : ℝ → E}
  {x y z u w K N : E} {D : Set ℝ} {f : ℝ → Triple3}
  {p q t s r T e v L a b c d j k S A B R σ : ℝ}

namespace Example
open Shooting.Tilt (mass base normal base_norm normal_norm weight gravity)
open Retune (Same shift shift_pair shift_outer)


open LongRange (shocks)

/-- Every member escapes with a bounded pair. The zero member
collides in every window. The others miss in the stated narrow band. -/
structure Fate (s : ℝ) (D : Set ℝ) (f : ℝ → Triple3) : Prop where
  complete : Ici 0 ⊆ D
  escape : Outcome D f
  hits : (shocks f).Infinite ↔ s = 0
  exact : s = 0 → ∀ T ≥ 0, ∃ t ∈ Ioo T (T+13), lengthAt f t = 0
  free : s ≠ 0 → ∀ t ≥ 0, Sundman.ordinary (f t) ∧ 1024 ≤ separation (f t) ∧
    24995/100000 * s ^ 2 < lengthAt f t ∧ lengthAt f t < 2
  every : s ≠ 0 → ∀ T ≥ 0, ∃ t ∈ Ioo T (T+15), IsLocalMin (lengthAt f) t
  closest : s ≠ 0 → ∀ t ≥ 0, IsLocalMin (lengthAt f) t →
    24995/100000 * s ^ 2 < lengthAt f t ∧
      lengthAt f t < 25006/100000 * s ^ 2

theorem fate (H : MaximalFlight mass lineUp V D f) (h : Profile p s V) :
    Fate s D f := by
  obtain ⟨v,_,hT⟩ := leaves H h
  refine ⟨hT.future,hT.outcome,⟨?_,?_⟩,fun hz _ => central H h hz,
    fun hn _ => separation_bounds H h hn,fun hn _ => close_in_every_window H h hn,
    fun hn _ => band H h hn⟩
  · intro hi
    by_contra hs
    exact hi (Set.finite_empty.subset fun t ht =>
      False.elim (ht.2 (separation_bounds H h hs ht.1).1))
  intro hz
  apply LongRange.Contacts.infinite
  apply frequently_atTop.mpr
  intro T
  obtain ⟨t,ht,he⟩ := central H h hz (le_max_left 0 T)
  exact ⟨t,(le_max_right _ _).trans ht.1.le,he⟩

theorem launch (h : Window p s) :
    Same mass lineUp (coast p) (initial p s) ∧
    mass.relative lineUp (initial p s) = 684*p ∧
    mass.energyOf lineUp (initial p s) = p^2/3-(1+2/2053+2/2051) ∧
    Shooting.Inclined.total mass lineUp (initial p s) = 0 ∧
    (∃ D f, MaximalFlight mass lineUp (initial p s) D f) ∧
    ∀ D f, MaximalFlight mass lineUp (initial p s) D f → Fate (transverse p s) D f :=
  ⟨preserved p s,dilation p s,energy p s,total_zero p s,
    spatial _ _ _ ordinary,fun _ _ H => fate H h.profile⟩

end Example

end Tidal.Shear

end ThreeBody.Space
