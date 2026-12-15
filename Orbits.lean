module

public import ThreeBody.SpatialKeplerRecognition
public import Observations

/-! # The limiting periodic motion for two checked right triangles -/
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

end ThreeBody.Space.Tidal.Scattering
