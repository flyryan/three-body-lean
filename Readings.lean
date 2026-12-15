module

public import ThreeBody.SpaceFlyoutCoulombEchoCases
import BurrauKernel
import RightProof.Complete

/-! # Energy and periodic separation from the size record for two right triangles -/
@[expose] public section
open Set Filter
namespace ThreeBody.Space.Tidal.LongRange.Echo

open ThreeBody.Release
open Newton.Family (Box9)
variable {Q V : Triple3}

/-- Both position and velocity may vary independently inside the stated boxes. -/
theorem burrau_box (hp : Box9 (1/2^1200) Q Seven.initial) (hv : Box9 (1/2^1200) V 0) :
    ∃! f, Passage.Measured Seven.masses (1/2500) 4 19 Q V f ∧
      Identified Seven.masses (Seven.masses.energyOf Q V) f :=
  first Newton.Radix.checked hp hv

theorem burrau_rest :
    ∃! f, Passage.Measured Seven.masses (1/2500) 4 19 Seven.initial 0 f ∧
      Identified Seven.masses (Seven.masses.energyOf Seven.initial 0) f :=
  burrau_box (Box9.refl (by positivity) _) (Box9.refl (by positivity) _)

open Newton.Pythagoras

theorem second_box (hp : Perturbed Q V) :
    ∃! f, Passage.Measured system (1/1000) 5 50 Q V f ∧
      Identified system (system.energyOf Q V) f :=
  second Newton.Pythagoras.checked hp

theorem second_rest :
    ∃! f, Passage.Measured system (1/1000) 5 50 Newton.Pythagoras.initial 0 f ∧
      Identified system (system.energyOf Newton.Pythagoras.initial 0) f :=
  second_box Perturbed.base

end ThreeBody.Space.Tidal.LongRange.Echo
