module

public import Bravo.Prediction
import RightTriangle
import RightProof.Complete

/-! Physical predictions from the spatial 36–77–85 launch. -/
@[expose] public section
noncomputable section
namespace Bravo
open Set ThreeBody ThreeBody.Space Ephem Newton.Pythagoras
variable {Q V:Triple3}

theorem spatial (hp:Perturbed Q V) :
    ∃! f, MaximalFlight system Q V univ f ∧
      (∀ t,Newton.Apart (f t) (1/1000)) ∧
      Program (rangeAt f) ∧ Program (fun t=>rangeAt f (-t)):=
  twice_all Newton.Pythagoras.checked hp

theorem rest :
    ∃! f, MaximalFlight system initial 0 univ f ∧
      (∀ t,Newton.Apart (f t) (1/1000)) ∧
      Program (rangeAt f) ∧ Program (fun t=>rangeAt f (-t)):=
  spatial Perturbed.base

end Bravo
