# Checking the fourteen prediction formulas at changing launch speeds

[Proof index](ProofIndex.md#complete-axiom-audit) · [Lean audit](../Audit.lean) · [Verification](Verification.md)

[How the prediction test works](Predictions.md) · [Reproduce the check](../checks/README.md#checking-the-speed-formulas)

## A uniform slope estimate for the fourteen polynomials

* [`Space.Newton.Family.variation`](../ThreeBody/SpatialResponseSlope.lean#L24)
* [`Space.Newton.Family.table_slopes`](../ThreeBody/SpatialResponseSlope.lean#L47)
* [`Space.Newton.Family.slope_nonneg`](../ThreeBody/SpatialResponseVariation.lean#L19)
* [`Space.Newton.Family.center_move`](../ThreeBody/SpatialResponseVariation.lean#L27)
* [`Space.Newton.Family.center_quarter`](../ThreeBody/SpatialResponseVariation.lean#L42)
* [`Space.Newton.Family.within_quarter`](../ThreeBody/SpatialResponseQuarter.lean#L27)
* [`Space.Newton.Family.quarter_enclosed`](../ThreeBody/SpatialResponseQuarter.lean#L36)
* [`Space.Newton.Family.Quarter.within`](../ThreeBody/SpatialResponseQuarter.lean#L41)
* [`Space.Newton.Family.predictions`](../ThreeBody/SpatialResponseQuarter.lean#L45)

## The velocity interval and independent changes in the starting data

* [`Space.Newton.Family.check12`](../ThreeBody/SpatialResponseCase.lean#L21)
* [`Space.Newton.Family.Box9.add`](../ThreeBody/SpatialResponseAround.lean#L19)
* [`Space.Newton.Family.Box9.mono`](../ThreeBody/SpatialResponseAround.lean#L25)
* [`Space.Newton.Family.Around.base`](../ThreeBody/SpatialResponseAround.lean#L35)
* [`Space.Newton.Family.Around.range`](../ThreeBody/SpatialResponseAround.lean#L39)
* [`Space.Newton.Family.Around.exact`](../ThreeBody/SpatialResponseAround.lean#L44)
* [`Space.Newton.Family.fifthNarrow`](../ThreeBody/SpatialResponseResult.lean#L30)
* [`Space.Newton.Family.Outcome.predicted`](../ThreeBody/SpatialResponseResult.lean#L32)
* [`Space.Newton.Family.calibrated`](../ThreeBody/SpatialResponseResult.lean#L43)
* [`Space.Newton.Family.interval`](../ThreeBody/SpatialResponseResult.lean#L55)
