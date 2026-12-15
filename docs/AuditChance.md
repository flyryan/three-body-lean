# How often a very close approach occurs

[Proof index](ProofIndex.md#complete-axiom-audit) · [Lean audit](../Audit.lean) · [Verification](Verification.md)

[The theorem and proof guide](Chance.md) explain how the chance of a visit changes as the target distance shrinks.

## The finite intervals and the cutoff

* [`Space.Tidal.Shooting.Slow.Tube.head_iff`](../ThreeBody/SpatialTubeIntervals.lean#L28)
* [`Space.Tidal.Shooting.Slow.Tube.finite`](../ThreeBody/SpatialTubeIntervals.lean#L44)
* [`Space.Tidal.Shooting.Slow.Tube.inside`](../ThreeBody/SpatialTubeIntervals.lean#L58)
* [`Space.Tidal.Shooting.Slow.Tube.cover`](../ThreeBody/SpatialTubeTail.lean#L18)
* [`Space.Tidal.Shooting.Slow.Tube.covered`](../ThreeBody/SpatialTubeTail.lean#L34)
* [`Space.Tidal.Shooting.Slow.Tube.separate`](../ThreeBody/SpatialTubeTail.lean#L55)
* [`Space.Tidal.Shooting.Slow.Tube.tail_length`](../ThreeBody/SpatialTubeLength.lean#L18)
* [`Space.Tidal.Shooting.Slow.Tube.window`](../ThreeBody/SpatialTubeLength.lean#L24)
* [`Space.Tidal.Shooting.Slow.Tube.head_bound`](../ThreeBody/SpatialTubeLength.lean#L29)
* [`Space.Tidal.Shooting.Slow.Tube.head_exact`](../ThreeBody/SpatialTubeLength.lean#L39)
* [`Space.Tidal.Shooting.Slow.Tube.upper`](../ThreeBody/SpatialTubeLength.lean#L53)
* [`Space.Tidal.Shooting.Slow.Tube.lower`](../ThreeBody/SpatialTubeLength.lean#L61)
* [`Space.Tidal.Shooting.Slow.Tube.order_cut`](../ThreeBody/SpatialTubeCut.lean#L19)
* [`Space.Tidal.Shooting.Slow.Tube.cut_top`](../ThreeBody/SpatialTubeCut.lean#L22)
* [`Space.Tidal.Shooting.Slow.Tube.cut_below`](../ThreeBody/SpatialTubeCut.lean#L29)
* [`Space.Tidal.Shooting.Slow.Tube.cut_above`](../ThreeBody/SpatialTubeCut.lean#L34)
* [`Space.Tidal.Shooting.Slow.Tube.cut_limit`](../ThreeBody/SpatialTubeCut.lean#L39)
* [`Space.Tidal.Shooting.Slow.Tube.left_scale`](../ThreeBody/SpatialTubeCut.lean#L49)
* [`Space.Tidal.Shooting.Slow.Tube.right_scale`](../ThreeBody/SpatialTubeCut.lean#L54)
* [`Space.Tidal.Shooting.Slow.Tube.hsmall`](../ThreeBody/SpatialTubeBands.lean#L18)
* [`Space.Tidal.Shooting.Slow.Tube.initial`](../ThreeBody/SpatialTubeBands.lean#L20)
* [`Space.Tidal.Shooting.Slow.Tube.eventual_left`](../ThreeBody/SpatialTubeBands.lean#L33)
* [`Space.Tidal.Shooting.Slow.Tube.eventual_right`](../ThreeBody/SpatialTubeBands.lean#L51)

## Neighborhood length and dimension

* [`Space.Tidal.Shooting.Slow.Tube.estimate_limit`](../ThreeBody/SpatialTubeLimit.lean#L22)
* [`Space.Tidal.Shooting.Slow.Tube.parameter`](../ThreeBody/SpatialTubeLimit.lean#L33)
* [`Space.Tidal.Shooting.Slow.Tube.scaled`](../ThreeBody/SpatialTubeLimit.lean#L46)
* [`Space.Tidal.Shooting.Slow.Tube.root_tends`](../ThreeBody/SpatialTubeContent.lean#L18)
* [`Space.Tidal.Shooting.Slow.Tube.power_scale`](../ThreeBody/SpatialTubeContent.lean#L28)
* [`Space.Tidal.Shooting.Slow.Tube.coefficient`](../ThreeBody/SpatialTubeContent.lean#L43)
* [`Space.Tidal.Shooting.Slow.Tube.content`](../ThreeBody/SpatialTubeContent.lean#L49)
* [`Space.Tidal.Shooting.Slow.Tube.logarithm`](../ThreeBody/SpatialTubeDimension.lean#L18)
* [`Space.Tidal.Shooting.Slow.Tube.minkowski_dimension`](../ThreeBody/SpatialTubeDimension.lean#L40)

## From velocity to a physical encounter

* [`Space.Tidal.Shooting.Slow.Tube.close_finite`](../ThreeBody/SpatialTubeEncounter.lean#L28)
* [`Space.Tidal.Shooting.Slow.Tube.from_min`](../ThreeBody/SpatialTubeEncounter.lean#L33)
* [`Space.Tidal.Shooting.Slow.Tube.to_min`](../ThreeBody/SpatialTubeEncounter.lean#L43)
* [`Space.Tidal.Shooting.Slow.Tube.open_pass`](../ThreeBody/SpatialTubeEncounter.lean#L50)
* [`Space.Tidal.Shooting.Slow.Tube.measurable_close`](../ThreeBody/SpatialTubeMeasurable.lean#L25)
* [`Space.Tidal.Shooting.Slow.Tube.every_flight`](../ThreeBody/SpatialTubeMeasurable.lean#L44)
* [`Space.Tidal.Shooting.Slow.Tube.thin`](../ThreeBody/SpatialTubeLocalize.lean#L18)
* [`Space.Tidal.Shooting.Slow.Tube.broad`](../ThreeBody/SpatialTubeLocalize.lean#L38)
* [`Space.Tidal.Shooting.Slow.Tube.tube_scale`](../ThreeBody/SpatialTubeLocalize.lean#L52)
* [`Space.Tidal.Shooting.Slow.Tube.allowance`](../ThreeBody/SpatialTubeComparison.lean#L18)
* [`Space.Tidal.Shooting.Slow.Tube.near_in`](../ThreeBody/SpatialTubeComparison.lean#L33)
* [`Space.Tidal.Shooting.Slow.Tube.near_out`](../ThreeBody/SpatialTubeComparison.lean#L49)
* [`Space.Tidal.Shooting.Slow.Tube.absorb`](../ThreeBody/SpatialTubeSandwich.lean#L18)
* [`Space.Tidal.Shooting.Slow.Tube.sandwich`](../ThreeBody/SpatialTubeSandwich.lean#L24)

## The fraction of launches, including those with positive clearance

* [`Space.Tidal.Shooting.Slow.Tube.prefix_limit`](../ThreeBody/SpatialTubeFrequency.lean#L18)
* [`Space.Tidal.Shooting.Slow.Tube.around`](../ThreeBody/SpatialTubeFrequency.lean#L28)
* [`Space.Tidal.Shooting.Slow.Tube.scaled_close`](../ThreeBody/SpatialTubeFrequency.lean#L39)
* [`Space.Tidal.Shooting.Slow.Tube.constant`](../ThreeBody/SpatialTubeLaw.lean#L19)
* [`Space.Tidal.Shooting.Slow.Tube.close_length`](../ThreeBody/SpatialTubeLaw.lean#L26)
* [`Space.Tidal.Shooting.Slow.Tube.proportion`](../ThreeBody/SpatialTubeLaw.lean#L42)
* [`Space.Tidal.Shooting.Slow.Tube.countable`](../ThreeBody/SpatialTubeSafe.lean#L24)
* [`Space.Tidal.Shooting.Slow.Tube.negligible`](../ThreeBody/SpatialTubeSafe.lean#L27)
* [`Space.Tidal.Shooting.Slow.Tube.measurable_safe`](../ThreeBody/SpatialTubeSafe.lean#L29)
* [`Space.Tidal.Shooting.Slow.Tube.same_length`](../ThreeBody/SpatialTubeSafe.lean#L32)
* [`Space.Tidal.Shooting.Slow.Tube.flight`](../ThreeBody/SpatialTubeSafe.lean#L37)
* [`Space.Tidal.Shooting.Slow.Tube.visits`](../ThreeBody/SpatialTubeSafe.lean#L51)
* [`Space.Tidal.Shooting.Slow.Tube.dilation`](../ThreeBody/SpatialTubeRatio.lean#L18)
* [`Space.Tidal.Shooting.Slow.Tube.ratio`](../ThreeBody/SpatialTubeRatio.lean#L23)
* [`Space.Tidal.Shooting.Slow.Tube.eighth`](../ThreeBody/SpatialTubeRatio.lean#L43)
* [`Space.Tidal.Shooting.Slow.Tube.statistics`](../ThreeBody/SpatialTubeResults.lean#L38)
* [`Space.Tidal.Shooting.Slow.Tube.general`](../ThreeBody/SpatialTubeResults.lean#L43)
* [`Space.Tidal.Shooting.Slow.Tube.fixed_speed`](../ThreeBody/SpatialTubeResults.lean#L47)
* [`Space.Tidal.Shooting.Slow.Tube.fixed_energy`](../ThreeBody/SpatialTubeResults.lean#L50)
