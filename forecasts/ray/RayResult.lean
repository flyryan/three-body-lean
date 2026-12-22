module

public import RayRelease
import BurrauKernel
import EphemTightJoin

@[expose] public noncomputable section
namespace Drive.Ray
open Set ThreeBody ThreeBody.Space ThreeBody.Release Ephem
open Newton.Family (Box9)
open Seven (masses)

def Record (R : ℝ → ℝ) := Windows R ∧ Report R ∧ Forecast R

theorem spatial {Q V : Triple3}
    (hp : Box9 (1/2^1200) Q Seven.initial) (hv : Box9 (1/2^1200) V 0) :
    ∃! f, MaximalFlight masses Q V univ f ∧
      (∀ t, Newton.Apart (f t) (1/2500)) ∧
      Record (rangeAt f) ∧ Record (fun t => rangeAt f (-t)) :=
  both Newton.Radix.checked Newton.Radix.checkedFine hp hv

theorem rest :
    ∃! f, MaximalFlight masses Seven.initial 0 univ f ∧
      (∀ t, Newton.Apart (f t) (1/2500)) ∧
      Record (rangeAt f) ∧ Record (fun t => rangeAt f (-t)) :=
  spatial (Box9.refl (by positivity) _) (Box9.refl (by positivity) _)

end Drive.Ray
