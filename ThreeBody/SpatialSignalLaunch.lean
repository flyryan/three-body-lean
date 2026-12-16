module

public import ThreeBody.SpatialSignalRecord

/-! # One finite list of exact launch derivatives fixes the entire size history -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Signal

open ThreeBody.Release
open Tidal.LongRange (inertiaAt)
variable {M N : Masses} {X Y V W : Triple3} {a : ℕ → Sphere}
  {D F : Set ℝ} {f g : ℝ → Triple3} {x t : ℝ}


/-- At launch, order i can be evaluated from the masses, positions, velocities,
three inverse distances and the reciprocal total mass using polynomial operations. -/
lemma at_launch (H : MaximalFlight M X V D f) (hx : Sundman.ordinary X) (i : ℕ) :
    iteratedDeriv i (inertiaAt M f) 0 = (jet i).val ⟨M,X,V⟩ := by
  have ho : Sundman.ordinary (f 0) := H.position.symm ▸ hx
  have hh := (derivative_near H.flight H.flight.origin ho i).self_of_nhds
  simpa only [sample,H.position,H.velocity.deriv] using hh

/-- The order is uniform over both systems and independent of their lifetimes.
All derivatives use physical time, including order zero (the value itself). -/
theorem finite_launch :
    ∃ n : ℕ, ∀ {M N : Masses} {X Y V W : Triple3} {D F : Set ℝ}
      {f g : ℝ → Triple3},
      MaximalFlight M X V D f → MaximalFlight N Y W F g →
      Sundman.ordinary X → Sundman.ordinary Y →
      ((∀ i ≤ n, iteratedDeriv i (inertiaAt M f) 0 =
        iteratedDeriv i (inertiaAt N g) 0) ↔ SameRecord M N D F f g) := by
  obtain ⟨n,h⟩ := finite_record
  refine ⟨n,?_⟩
  intro M N X Y V W D F f g H K hx hy
  exact h H K hx hy ⟨H.flight.origin,K.flight.origin⟩
    (by rw [H.position];exact hx) (by rw [K.position];exact hy)

/-- The same statement as a comparison of finitely many polynomial functions
on phase space. It involves no trajectory on the left side of the equivalence. -/
theorem finite_inputs :
    ∃ n : ℕ, ∀ {M N : Masses} {X Y V W : Triple3} {D F : Set ℝ}
      {f g : ℝ → Triple3},
      MaximalFlight M X V D f → MaximalFlight N Y W F g →
      Sundman.ordinary X → Sundman.ordinary Y →
      ((∀ i ≤ n, (jet i).val ⟨M,X,V⟩ = (jet i).val ⟨N,Y,W⟩) ↔ SameRecord M N D F f g) := by
  obtain ⟨n,h⟩ := finite_launch
  refine ⟨n,?_⟩
  intro M N X Y V W D F f g H K hx hy
  simpa only [at_launch H hx,at_launch K hy] using h H K hx hy

end ThreeBody.Space.Signal
