module

public import ThreeBody.SpatialSignalStart

/-! # From the size record of recurrent identical partners to the whole initial state -/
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

lemma contact_shape (H : MaximalFlight M P V D f)
    (ho : Outcome D f) (hc : Contacts f) : ∃ t ∈ D, ¬Sides.Equilateral (f t) := by
  obtain ⟨t,hb,ht⟩ := (hc.and_eventually (eventually_in ho)).exists
  change ‖(f t).2.2-(f t).2.1‖ = 0 at hb
  refine ⟨t,ht,?_⟩
  rintro ⟨hl,hr⟩
  have hi : 0 < M.spread (f t) := (H.flight.laws t ht).apart
  rw [norm_sub_rev (f t).1 (f t).2.2] at hr
  simp only [Masses.spread,Masses.relative,real_inner_self_eq_norm_sq,
    hl,←hr,hb,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,add_zero,
    lt_self_iff_false] at hi

lemma start_from_history {B : Masses} {h : ℝ → Triple3}
    (H : MaximalFlight M P V D f) (hp : Sundman.ordinary P) (hq : Sundman.ordinary Q)
    (ho : Outcome D f) (hc : Contacts f) (hs : Scale s N B)
    (he : ∃ U Z u, Renamed B (s • Q) (s • W) h M U Z u ∧ MaximalFlight M U Z F u ∧
      History M D F f u) : SameStart M N P V Q W := by
  obtain ⟨U,Z,u,hr,K,hh⟩ := he
  obtain ⟨k,hb,hu,hv,_⟩ := hr.permutation
  have hu' : Sundman.ordinary U := hu ▸ (k.ordinary _).mpr ((Scale.regular_iff hs.pos _).mpr hq)
  have hx : Sides.History D F f u := ⟨hh.1,hh.2.2⟩
  refine ⟨s,B,k,hs,hb,?_⟩
  rw [hu,hv,←together_iff H K hp hu']
  rcases (Congruence.classify H K hp hu').mp hx with h|⟨_,h⟩
  · exact h
  obtain ⟨t,ht,hn⟩ := contact_shape H ho hc
  exact (hn (h t ht)).elim

/-- A tail, with no labels or masses supplied for the competing system. -/
theorem twins_start (H : MaximalFlight M P V D f) (K : MaximalFlight N Q W F g)
    (hp : Sundman.ordinary P) (hq : Sundman.ordinary Q)
    (ho : Outcome D f) (hc : Contacts f) (hm : M.m₂=M.m₃)
    (ht : ∀ᶠ t in atTop, t ∈ F) (hi : inertiaAt M f =ᶠ[atTop] inertiaAt N g) :
    SameStart M N P V Q W := by
  obtain ⟨s,B,u,hs,hg,L,_,he⟩ := Scale.ambiguity K hq M.grav
  have ht' := hi.trans (ht.mono (fun _ h => he h))
  have he' := (Often.record H ho hc ht ht').symmetric H L ho hg.symm hm
  exact start_from_history H hp hq ho hc hs he'.history

theorem twins_record (H : MaximalFlight M P V D f) (K : MaximalFlight N Q W F g)
    (hp : Sundman.ordinary P) (hq : Sundman.ordinary Q)
    (ho : Outcome D f) (hc : Contacts f) (hm : M.m₂=M.m₃) :
    Signal.SameRecord M N D F f g ↔ SameStart M N P V Q W := by
  refine ⟨fun h => ?_,fun h => h.record H K hp hq⟩
  obtain ⟨ht,hi⟩ := tail_of_record ho h
  exact twins_start H K hp hq ho hc hm ht hi

end ThreeBody.Space.Tidal.LongRange.Impact
