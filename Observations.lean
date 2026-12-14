module

public import ThreeBody.SpaceFlyoutDelay
public import ThreeBody.SpaceFlyoutInstant
import RightProof.Complete
import BurrauKernel

/-! # The six comparisons on two fully checked releases -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Tidal.Detection

open ThreeBody.Release

theorem first_triangle {D : Set ℝ} {f : ℝ → Triple3} {Q V : Triple3}
    (hp : Newton.Family.Box9 (1/2^1200) Q Seven.initial)
    (hv : Newton.Family.Box9 (1/2^1200) V 0)
    (H : MaximalFlight Seven.masses Q V D f) :
    72 ∈ D ∧ Test Seven.masses (f 72) (deriv f 72) :=
  burrau_detection Newton.Radix.checked hp hv H

theorem first_at_rest :
    ∃ D f, MaximalFlight Seven.masses Seven.initial 0 D f ∧
      72 ∈ D ∧ Test Seven.masses (f 72) (deriv f 72) := by
  obtain ⟨D,f,H⟩ := spatial Seven.masses Seven.initial 0 Horizon.ordinary_seven
  exact ⟨D,f,H,first_triangle (Newton.Family.Box9.refl (by positivity) _)
      (Newton.Family.Box9.refl (by positivity) _) H⟩

open Newton.Pythagoras

theorem second_triangle {D : Set ℝ} {f : ℝ → Triple3} {Q V : Triple3}
    (hp : Perturbed Q V) (H : MaximalFlight system Q V D f) :
    67 ∈ D ∧ ¬ Test system (f 67) (deriv f 67) ∧
    ∀ t ≥ 162, t ∈ D ∧ Test system (f t) (deriv f t) :=
  checked.detection hp H

theorem second_at_rest :
    ∃ D f, MaximalFlight system initial 0 D f ∧
      67 ∈ D ∧ ¬ Test system (f 67) (deriv f 67) ∧
      ∀ t ≥ 162, t ∈ D ∧ Test system (f t) (deriv f t) := by
  obtain ⟨D,f,H⟩ := spatial system initial 0 Perturbed.base.ordinary
  exact ⟨D,f,H,second_triangle Perturbed.base H⟩

end ThreeBody.Space.Tidal.Detection
