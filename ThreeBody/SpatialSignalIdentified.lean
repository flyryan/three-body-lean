module

public import ThreeBody.SpatialSignalTwins

/-! # When a single scalar determines every body -/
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

/-- No masses, value of gravity, stage of escape or collision pattern
are assumed for a competing ordinary launch. -/
def Identified (M : Masses) (P V : Triple3) (D : Set ℝ) (f : ℝ → Triple3) : Prop :=
  ∀ {N : Masses} {Q W : Triple3} {F : Set ℝ} {g : ℝ → Triple3},
    MaximalFlight N Q W F g → Sundman.ordinary Q →
    Signal.SameRecord M N D F f g → SameStart M N P V Q W

theorem twins_identified (H : MaximalFlight M P V D f) (hp : Sundman.ordinary P)
    (ho : Outcome D f) (hc : Contacts f) (hm : M.m₂=M.m₃) : Identified M P V D f :=
  fun K hq => (twins_record H K hp hq ho hc hm).mp

theorem Identified.samples (h : Identified M P V D f)
    (H : MaximalFlight M P V D f) (K : MaximalFlight N Q W F g)
    (hp : Sundman.ordinary P) (hq : Sundman.ordinary Q) (ht : t ∈ D ∩ F) :
    (∃ᶠ u in 𝓝[≠] t, inertiaAt M f u = inertiaAt N g u) ↔ SameOrbit M N P V Q W D F f g := by
  constructor
  · intro he
    exact (h K hq (Signal.from_samples H K hp hq ht he)).orbit H K hp hq
  intro he
  apply Eventually.frequently
  filter_upwards [mem_nhdsWithin_of_mem_nhds (H.flight.isOpen.mem_nhds ht.1)] with u hu
  exact he.size hu

/-- At any one common regular time a uniform finite order suffices to
determine both launches and the entire motions. No value of n is required here. -/
theorem identified_order :
    ∃ n : ℕ, ∀ {M N : Masses} {P V Q W : Triple3} {D F : Set ℝ}
      {f g : ℝ → Triple3} {t : ℝ},
      MaximalFlight M P V D f → MaximalFlight N Q W F g →
      Sundman.ordinary P → Sundman.ordinary Q → Identified M P V D f →
      t ∈ D ∩ F → Sundman.ordinary (f t) → Sundman.ordinary (g t) →
      ((∀ i ≤ n, iteratedDeriv i (inertiaAt M f) t =
        iteratedDeriv i (inertiaAt N g) t) ↔ SameStart M N P V Q W) ∧
      (SameStart M N P V Q W ↔ SameOrbit M N P V Q W D F f g) := by
  obtain ⟨n,hn⟩ := Signal.finite_record
  refine ⟨n,?_⟩
  intro M N P V Q W D F f g t H K hp hq h ht hf hg
  rw [hn H K hp hq ht hf hg]
  exact ⟨⟨h K hq,fun he => he.record H K hp hq⟩,
      ⟨fun he => he.orbit H K hp hq,SameOrbit.start⟩⟩

theorem twins_at_launch :
    ∃ n : ℕ, ∀ {M N : Masses} {P V Q W : Triple3} {D F : Set ℝ}
      {f g : ℝ → Triple3},
      MaximalFlight M P V D f → MaximalFlight N Q W F g →
      Sundman.ordinary P → Sundman.ordinary Q → Outcome D f → Contacts f → M.m₂=M.m₃ →
      ((∀ i ≤ n, iteratedDeriv i (inertiaAt M f) 0 =
        iteratedDeriv i (inertiaAt N g) 0) ↔ SameOrbit M N P V Q W D F f g) := by
  obtain ⟨n,hn⟩ := identified_order
  refine ⟨n,?_⟩
  intro M N P V Q W D F f g H K hp hq ho hc hm
  obtain ⟨h₁,h₂⟩ := hn H K hp hq (twins_identified H hp ho hc hm)
    ⟨H.flight.origin,K.flight.origin⟩ (H.position.symm ▸ hp) (K.position.symm ▸ hq)
  exact h₁.trans h₂

open Endpoint.LimitCase

/-- An exact example. Its competing system is free to change even G. -/
theorem identified_example :
    ∃ D f, MaximalFlight system positions velocities D f ∧ Outcome D f ∧ Contacts f ∧
      Identified system positions velocities D f := by
  obtain ⟨D,f,H,ho,hc,_⟩ := blind_example
  exact ⟨D,f,H,ho,hc,twins_identified H Endpoint.LimitCase.ordinary ho hc rfl⟩

end ThreeBody.Space.Tidal.LongRange.Impact
