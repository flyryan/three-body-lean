module

public import ThreeBody.SpatialKeplerRecognition
public import ThreeBody.SpatialPassageFirst
public import ThreeBody.SpatialSightRecord
public import Observations
import RightProof.Complete
import BurrauKernel

/-! # Permanent escape, individual speeds and changes in distance for two right triangles -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Tidal.Scattering

open ThreeBody.Release
variable {D : Set ℝ} {f : ℝ → Triple3} {Q V : Triple3}

theorem burrau_family (hp : Newton.Family.Box9 (1/2^1200) Q Seven.initial)
    (hv : Newton.Family.Box9 (1/2^1200) V 0)
    (H : MaximalFlight Seven.masses Q V D f) : Quantified Seven.masses D f := by
  obtain ⟨ht,he⟩ := Detection.first_triangle hp hv H
  exact quantified H (he.hyperbolic ht H)

theorem burrau_at_rest :
    ∃ D f, MaximalFlight Seven.masses Seven.initial 0 D f ∧ Quantified Seven.masses D f := by
  obtain ⟨D,f,H,ht,he⟩ := Detection.first_at_rest
  exact ⟨D,f,H,quantified H (he.hyperbolic ht H)⟩

open Newton.Pythagoras

theorem second_family (hp : Perturbed Q V) (H : MaximalFlight system Q V D f) :
    Quantified system D f := by
  obtain ⟨ht,he⟩ := (Detection.second_triangle hp H).2.2 162 le_rfl
  exact quantified H (he.hyperbolic ht H)

theorem second_at_rest :
    ∃ D f, MaximalFlight system initial 0 D f ∧ Quantified system D f := by
  obtain ⟨D,f,H,_,_,he⟩ := Detection.second_at_rest
  obtain ⟨ht,hh⟩ := he 162 le_rfl
  exact ⟨D,f,H,quantified H (hh.hyperbolic ht H)⟩

/-- For every release in the 18-dimensional box, the two long distances
have the same positive growth rate. In every sufficiently late interval of
one limiting binary period, each of the three relative speeds takes every
value between 4 and 19. See Passage.Measured and Passage.Sweep. -/
theorem burrau_speeds (hp : Newton.Family.Box9 (1/2^1200) Q Seven.initial)
    (hv : Newton.Family.Box9 (1/2^1200) V 0) :
    ∃! f, Passage.Measured Seven.masses (1/2500) 4 19 Q V f :=
  Passage.first_triangle Newton.Radix.checked hp hv

theorem burrau_speeds_at_rest :
    ∃! f, Passage.Measured Seven.masses (1/2500) 4 19 Seven.initial 0 f :=
  burrau_speeds (Newton.Family.Box9.refl (by positivity) _)
    (Newton.Family.Box9.refl (by positivity) _)

/-- The second 18-dimensional box gives the speed interval from 5 to 50. -/
theorem second_speeds (hp : Perturbed Q V) :
    ∃! f, Passage.Measured system (1/1000) 5 50 Q V f :=
  Passage.second_triangle Newton.Pythagoras.checked hp

theorem second_speeds_at_rest :
    ∃! f, Passage.Measured system (1/1000) 5 50 initial 0 f :=
  second_speeds Perturbed.base

/-- Reversals of actual distance. See Sight.Repeated for the recurring
signs and Sight.Repeated.record for the local extrema. -/
theorem burrau_reversal (hp : Newton.Family.Box9 (1/2^1200) Q Seven.initial)
    (hv : Newton.Family.Box9 (1/2^1200) V 0) :
    ∃! f, Sight.Repeated Seven.masses (1/2500) 4 19 8 Q V f :=
  Sight.first Newton.Radix.checked hp hv

theorem burrau_reversal_at_rest :
    ∃! f, Sight.Repeated Seven.masses (1/2500) 4 19 8 Seven.initial 0 f :=
  burrau_reversal (Newton.Family.Box9.refl (by positivity) _)
    (Newton.Family.Box9.refl (by positivity) _)

theorem second_reversal (hp : Perturbed Q V) :
    ∃! f, Sight.Repeated system (1/1000) 5 50 22 Q V f :=
  Sight.second Newton.Pythagoras.checked hp

theorem second_reversal_at_rest :
    ∃! f, Sight.Repeated system (1/1000) 5 50 22 initial 0 f :=
  second_reversal Perturbed.base

end ThreeBody.Space.Tidal.Scattering
