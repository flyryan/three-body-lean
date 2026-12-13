# Two examples checked entirely by the Lean kernel

[Proof index](ProofIndex.md#complete-axiom-audit) · [Lean audit](../Audit.lean) · [Verification](Verification.md)

[The starting data, outputs and scope](KernelRuns.md) · [All seven passes in the larger test](Encounters.md)

## A short forecast for the original starting data

* [`Space.Newton.FirstStep.checked`](../ThreeBody/SpatialInitialCheck.lean#L25)
* [`Space.Newton.FirstStep.report`](../ThreeBody/SpatialInitialResult.lean#L26)
* [`Space.Newton.FirstStep.ready`](../ThreeBody/SpatialInitialResult.lean#L28)
* [`Space.Newton.FirstStep.from_start`](../ThreeBody/SpatialInitialResult.lean#L39)

## Two distinct visits from a fast launch

* [`Space.Newton.Flythrough.valid`](../ThreeBody/SpatialTwoFlybys.lean#L18)
* [`Space.Newton.Flythrough.accepted`](../ThreeBody/SpatialFlybyCheck.lean#L16)
* [`Space.Newton.Flythrough.passes`](../ThreeBody/SpatialFlybyResult.lean#L18)
* [`Space.Newton.Flythrough.correct`](../ThreeBody/SpatialFlybyResult.lean#L32)
* [`Space.Newton.Flythrough.two_visits`](../ThreeBody/SpatialFlybyResult.lean#L40)
* [`Space.Newton.Flythrough.turns`](../ThreeBody/SpatialFlybyTurns.lean#L26)
* [`Space.Newton.Flythrough.from_input`](../ThreeBody/SpatialFlybyTurns.lean#L48)
* [`Space.Newton.Flythrough.reject_reports`](../ThreeBody/SpatialFlybyControls.lean#L25)
* [`Space.Newton.Flythrough.reject_changes`](../ThreeBody/SpatialFlybyControls.lean#L35)
