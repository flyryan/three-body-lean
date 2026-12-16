module

public import ThreeBody.SpatialSignalTests

/-! # Recovering masses from the initial record in two physical examples -/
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

/-- An ordinary release with an unknown mass list and no prescribed total.
Finite data at launch force both marked contacts, on opposite sides of time zero,
and the competitor's lifetime, mass list, energy and angular momentum. -/
theorem shuttle_readings (hn : Sufficient n) :
    ∃ f, MaximalFlight Shuttle.body Shuttle.start (Shuttle.kick 1) univ f ∧
      ∃ s ∈ Ioc (0:ℝ) (1/100), ∃ t ∈ Ico (-(1:ℝ)/50) 0,
        Excluded Shuttle.body f s 32 ∧ Excluded Shuttle.body f t 1 ∧
        ∀ {N : Masses} {Q W : Triple3} {F : Set ℝ} {g : ℝ → Triple3},
        MaximalFlight N Q W F g → Sundman.ordinary Q → N.G=1 →
        Readings n Shuttle.body N univ F f g →
        F=univ ∧ Ordered N 32 1 8 ∧ Excluded N g s 32 ∧ Excluded N g t 1 ∧
          N.energyOf Q W=1320000/41-440/3 ∧ spinSquare N Q W=0 := by
  obtain ⟨f,H,s,hs,t,ht,ha,hb,_,_,_,hr⟩ := Shuttle.mixed_example
  refine ⟨f,H,s,hs,t,ht,ha,hb,?_⟩
  intro N Q W F g K hq hg he
  have hh := hn H K Shuttle.ordinary hq he
  obtain ⟨hs',h₁⟩ := local_record H hh (mem_univ s)
  obtain ⟨ht',h₂⟩ := local_record H hh (mem_univ t)
  exact ⟨hh.lifetime.symm,hr K hg hs' ht' h₁ h₂⟩

open Endpoint.LimitCase

/-- The same finite comparison works in a second example with arbitrarily
late contacts. This time identification uses the total and gravity. -/
theorem repeated_readings (hn : Sufficient n) :
    ∃ D f, MaximalFlight system positions velocities D f ∧
      (∃ᶠ t in atTop, t ∈ D ∧ (f t).2.1=(f t).2.2 ∧ OneTest (inertiaAt system f) t) ∧
      ∀ {N : Masses} {Q W : Triple3} {F : Set ℝ} {g : ℝ → Triple3},
        MaximalFlight N Q W F g → Sundman.ordinary Q → Readings n system N D F f g →
        F=D ∧ N.energyOf Q W= -(35/176) ∧ spinSquare N Q W=0 ∧
          (N.G=245/968 → N.total=3 → N.m₁=1 ∧ N.m₂=1 ∧ N.m₃=1) := by
  obtain ⟨D,f,H,_,_,h⟩ := example_one
  refine ⟨D,f,H,h,?_⟩
  intro N Q W F g K hq he
  have hh := hn H K ordinary hq he
  obtain ⟨t,ht,_,hr⟩ := h.exists
  obtain ⟨ht',htg⟩ := local_record H hh ht
  exact ⟨hh.lifetime.symm,hr K ht' htg⟩

end ThreeBody.Space.Tidal.LongRange.Impact
