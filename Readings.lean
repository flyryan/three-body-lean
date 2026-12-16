module

public import ThreeBody.SpatialSignalWeigh
import BurrauKernel
import RightProof.Complete

/-! # Masses, energy and separation from one size record for two right triangles -/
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

/-- The mass of the escaper and both binary masses, up to interchanging
the latter. The first test uses the late trace and the second a finite jet. -/
theorem burrau_masses_box (hp : Box9 (1/2^1200) Q Seven.initial) (hv : Box9 (1/2^1200) V 0) :
    ∃! f, Passage.Measured Seven.masses (1/2500) 4 19 Q V f ∧
      Reveals Seven.masses (Seven.masses.energyOf Q V) univ f ∧
      ∃ n, Weighs n 0 Seven.masses (Seven.masses.energyOf Q V) univ f := by
  obtain ⟨f,⟨hf,hr⟩,hu⟩ := first_masses Newton.Radix.checked hp hv
  exact ⟨f,⟨hf,hr,measured_masses hf (by norm_num) hr⟩,fun _ h => hu _ ⟨h.1,h.2.1⟩⟩

theorem burrau_masses :
    ∃! f, Passage.Measured Seven.masses (1/2500) 4 19 Seven.initial 0 f ∧
      Reveals Seven.masses (Seven.masses.energyOf Seven.initial 0) univ f ∧
      ∃ n, Weighs n 0 Seven.masses (Seven.masses.energyOf Seven.initial 0) univ f :=
  burrau_masses_box (Box9.refl (by positivity) _) (Box9.refl (by positivity) _)

theorem second_masses_box (hp : Perturbed Q V) :
    ∃! f, Passage.Measured system (1/1000) 5 50 Q V f ∧
      Reveals system (system.energyOf Q V) univ f ∧
      ∃ n, Weighs n 0 system (system.energyOf Q V) univ f := by
  obtain ⟨f,⟨hf,hr⟩,hu⟩ := second_masses Newton.Pythagoras.checked hp
  exact ⟨f,⟨hf,hr,measured_masses hf (by norm_num) hr⟩,fun _ h => hu _ ⟨h.1,h.2.1⟩⟩

theorem second_masses_rest :
    ∃! f, Passage.Measured system (1/1000) 5 50 Newton.Pythagoras.initial 0 f ∧
      Reveals system (system.energyOf Newton.Pythagoras.initial 0) univ f ∧
      ∃ n, Weighs n 0 system (system.energyOf Newton.Pythagoras.initial 0) univ f :=
  second_masses_box Perturbed.base

end ThreeBody.Space.Tidal.LongRange.Echo
