module

public import ThreeBody.SpaceFlyoutCoulombExamples
public import ThreeBody.SpaceFlyoutCoulombTrigger

/-! # A finite or infinite set of actual collision times on the complete future ray -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open scoped ComplexConjugate
namespace Tidal.LongRange
open Burrau
open Ejection (jacobi separation force)
open BoundedPair (lengthAt Outcome turn)
open RadialPhase (Clock Repeats)
open Average (leading torque coefficient depth minima)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {Q V P : Triple3}
  {e t T s a b c ℓ r θ γ v : ℝ} {x y w d W U A B C L : E}
  {Y X Z J g : ℝ → E} {n : ℕ}
open Enclosures hiding Point point
open Search (Positions Point point realize)
variable {p : Problem} {m : ℕ}

open BoundedPair (Trial Five spare)

def shocks (f : ℝ → Triple3) := {t : ℝ | 0 ≤ t ∧ ¬ Sundman.ordinary (f t)}

theorem Contacts.infinite (h : Contacts f) : (shocks f).Infinite := by
  intro hfin
  obtain ⟨a,ha⟩ := hfin.bddAbove
  exact h.excludes (by
    filter_upwards [eventually_gt_atTop a,eventually_ge_atTop (0:ℝ)] with t ht hp
    have ho : Sundman.ordinary (f t) := by
      by_contra hn
      exact ht.not_ge (ha (show t ∈ shocks f from ⟨hp,hn⟩))
    exact norm_pos_iff.mpr ((ordinary_edges _).mp ho).2.1)

lemma shocks_finite (H : MaximalFlight M Q V D f) (hd : Ici 0 ⊆ D)
    (ha : ∀ᶠ t in atTop, Sundman.ordinary (f t)) : (shocks f).Finite := by
  obtain ⟨a,ha⟩ := eventually_atTop.1 ha
  apply (H.finite 0 H.flight.origin (max 0 a) (hd (le_max_left _ _))).subset
  rintro t ⟨ht,h⟩
  exact ⟨⟨ht,le_max_of_le_right ((lt_of_not_ge (fun hk => h (ha t hk))).le)⟩,h⟩

lemma complete_future (H : MaximalFlight M Q V D f) (ho : Ejection.Ejected D f) :
    Ici 0 ⊆ D := by
  obtain ⟨T,_,_,h,_⟩ := ho
  intro t ht
  exact H.flight.interval.Icc_subset H.flight.origin (h (le_max_left T t))
    ⟨ht,le_max_right _ _⟩

def Split (p : Problem) (b : Bool) :=
  ∃ hp : p.Valid, ∃ D f, p.Flight hp D f ∧ Ici 0 ⊆ D ∧ Outcome D f ∧
    (if b then (shocks f).Infinite else (shocks f).Finite)

theorem verdict {b : Bool} (hh : quick p n = some b) : Split p b := by
  obtain ⟨hp,hh⟩ := quick_sound hh
  obtain ⟨D,f,H⟩ := p.flight hp
  obtain ⟨ho,hb⟩ := hh D f H
  have hd := complete_future H ho.1
  refine ⟨hp,D,f,H,hd,ho,?_⟩
  cases b
  · exact shocks_finite H hd hb
  exact Contacts.infinite hb

open Example in
theorem contrast :
    Split (normalKick tiny) true ∧ Split (alongKick tiny) false ∧
    Split (unequals tiny) false ∧ Split (unequals 0) true := by
  have h : quick (unequals 0) 0 = some true :=
    congrArg (fun l : List (Option Bool) => (l.drop 6).headD none) launch_cases
  exact ⟨verdict Example.tilted,verdict Example.displaced,verdict Example.unequal,verdict h⟩

end Tidal.LongRange

end ThreeBody.Space
