module

public import ThreeBody.SpatialImprintWindow
public import ThreeBody.SpaceFlyoutCoulombImpactReconstruct

/-! # One scalar determines every recurrent escaping motion for arbitrary positive masses -/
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

variable {R : ℝ → ℝ → Prop}

lemma Eight.right {q v : ℝ → ℝ} (h : Eight p s q t) (he : q =ᶠ[𝓝 t] v) :
    Eight p s v t := by
  obtain ⟨z,b,hl,hr⟩ := h
  exact ⟨z,b,hl,hr.transport he⟩

/-- Different label orders, masses, values of gravity and clocks. The only
constraint on the clocks is the supplied relation at the reported pairs. -/
theorem FrequentlyEight.scaled (h : FrequentlyEight M N f g F R)
    (H : MaximalFlight M P V D f) (K : MaximalFlight N Q W F g) (ho : Outcome D f) :
    ∃ r B v, Scale r N B ∧ MaximalFlight B (r • Q) (r • W) F v ∧
      (∀ t∈F, v t=r • g t) ∧ Reconstruction M B (r • Q) (r • W) D F f v R := by
  obtain ⟨r,B,v,hr,hg,L,hl,he⟩ := Scale.ambiguity K (regular_launch K) M.grav
  have ha : FrequentlyEight M B f v F R := by
    apply h.mono
    rintro z ⟨hz,h₁,h₂,h₃⟩
    refine ⟨hz,h₁,h₂,h₃.right ?_⟩
    filter_upwards [L.flight.isOpen.mem_nhds h₂] with u hu
    exact he hu
  exact ⟨r,B,v,hr,L,hl,ha.reconstruct H L ho hg.symm⟩

theorem eight_start (H : MaximalFlight M P V D f) (K : MaximalFlight N Q W F g)
    (ho : Outcome D f) (hc : Contacts f) :
    FrequentlyEight M N f g F Eq ↔ SameStart M N P V Q W := by
  constructor
  · intro h
    obtain ⟨_,_,_,hs,_,_,hh⟩ := h.scaled H K ho
    exact hh.synced H hs
  intro h
  obtain ⟨ht,he⟩ := tail_of_record ho (h.record H K (regular_launch H) (regular_launch K))
  exact FrequentlyEight.record H ho hc ht he

/-- Any positive masses on both sides. For the true system a spectator
recedes at least linearly and the bounded pair collides arbitrarily late.
No corresponding hypothesis is required of the comparison. -/
theorem recurrent_identified (H : MaximalFlight M P V D f)
    (ho : Outcome D f) (hc : Contacts f) : Identified M P V D f := by
  intro N Q W F g K _ he
  obtain ⟨ht,hi⟩ := tail_of_record ho he
  exact (eight_start H K ho hc).mp (FrequentlyEight.record H ho hc ht hi)

theorem recurrent_record_iff (H : MaximalFlight M P V D f) (K : MaximalFlight N Q W F g)
    (ho : Outcome D f) (hc : Contacts f) :
    Signal.SameRecord M N D F f g ↔ SameStart M N P V Q W :=
  ⟨recurrent_identified H ho hc K (regular_launch K),
    fun h => h.record H K (regular_launch H) (regular_launch K)⟩

/-- Agreement of a single scalar at all sufficiently late times is
equivalent to agreement of the full motion in one fixed frame and scale. -/
theorem recurrent_tail_iff (H : MaximalFlight M P V D f) (K : MaximalFlight N Q W F g)
    (ho : Outcome D f) (hc : Contacts f) :
    ((∀ᶠ t in atTop, t ∈ F) ∧ inertiaAt M f =ᶠ[atTop] inertiaAt N g) ↔
    SameOrbit M N P V Q W D F f g := by
  constructor
  · rintro ⟨ht,he⟩
    have hs := (eight_start H K ho hc).mp (FrequentlyEight.record H ho hc ht he)
    exact hs.orbit H K (regular_launch H) (regular_launch K)
  exact fun h => tail_of_record ho ((recurrent_record_iff H K ho hc).mpr h.start)

end ThreeBody.Space.Tidal.LongRange.Impact
