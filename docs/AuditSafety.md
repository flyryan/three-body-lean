# Guaranteeing a time interval at zero angular momentum

[Proof index](ProofIndex.md#complete-axiom-audit) · [Lean audit](../Audit.lean) · [Verification](Verification.md)

[The exact test](Safety.md) · [Position program](Cartesian.md) · [Reproduce the tests](../checks/README.md#checking-a-time-before-running-the-forecast)

## A positive size bound forces the clock to reach its target

* [`Space.Horizon.reading_cont`](../ThreeBody/SpatialClockWindow.lean#L24)
* [`Space.Horizon.corridor_reaches`](../ThreeBody/SpatialClockWindow.lean#L31)
* [`Space.Horizon.clearance_pos`](../ThreeBody/SpatialSizeWindow.lean#L25)
* [`Space.Horizon.perimeter_of_size`](../ThreeBody/SpatialSizeWindow.lean#L28)
* [`Space.Horizon.guardSide_pos`](../ThreeBody/SpatialSizeWindow.lean#L38)
* [`Space.Horizon.guard_forward`](../ThreeBody/SpatialSizeWindow.lean#L44)
* [`Space.Horizon.guardAt_pos`](../ThreeBody/SpatialSizeWindow.lean#L69)
* [`Space.Horizon.floor_corridor`](../ThreeBody/SpatialSizeDeadline.lean#L18)
* [`Space.Horizon.floor_control`](../ThreeBody/SpatialSizeDeadline.lean#L46)
* [`Space.Horizon.floor_time`](../ThreeBody/SpatialSizeDeadline.lean#L51)

## Physical data and the minimum of a quadratic

* [`Space.Horizon.slope_bound`](../ThreeBody/SpatialInertiaParabola.lean#L22)
* [`Space.Horizon.radial_line`](../ThreeBody/SpatialInertiaParabola.lean#L33)
* [`Space.Horizon.parabola`](../ThreeBody/SpatialInertiaParabola.lean#L48)
* [`Space.Horizon.radial_reverse`](../ThreeBody/SpatialInertiaParabola.lean#L67)
* [`Space.Horizon.signed_parabola`](../ThreeBody/SpatialInertiaParabola.lean#L71)
* [`Space.Horizon.trough_le`](../ThreeBody/SpatialInertiaMinimum.lean#L22)
* [`Space.Horizon.trough_attained`](../ThreeBody/SpatialInertiaMinimum.lean#L45)
* [`Space.Horizon.time_fraction`](../ThreeBody/SpatialInertiaMinimum.lean#L59)
* [`Space.Horizon.finite_floor`](../ThreeBody/SpatialInertiaMinimum.lean#L74)
* [`Space.Horizon.inertia_start`](../ThreeBody/SpatialInputFloor.lean#L24)
* [`Space.Horizon.radial_start`](../ThreeBody/SpatialInputFloor.lean#L27)
* [`Space.Horizon.predicted_safe`](../ThreeBody/SpatialInputFloor.lean#L38)
* [`Space.Horizon.Safe.reached`](../ThreeBody/SpatialInputFloor.lean#L44)
* [`Space.Horizon.Safe.plan`](../ThreeBody/SpatialInputFloor.lean#L55)
* [`Space.Horizon.Safe.answers`](../ThreeBody/SpatialInputFloor.lean#L63)
* [`Space.Horizon.predicted_answers`](../ThreeBody/SpatialInputFloor.lean#L68)

## One table for a signed interval

* [`Space.Horizon.Shared.intermediate_time`](../ThreeBody/SpatialDirectional.lean#L28)
* [`Space.Horizon.Shared.directional_cut`](../ThreeBody/SpatialDirectional.lean#L40)
* [`Space.Horizon.Shared.directional_cover`](../ThreeBody/SpatialDirectional.lean#L62)
* [`Space.Horizon.Shared.nearer`](../ThreeBody/SpatialDirectionalPlan.lean#L27)
* [`Space.Horizon.Shared.inner_interval`](../ThreeBody/SpatialDirectionalPlan.lean#L31)
* [`Space.Horizon.Shared.reach_le`](../ThreeBody/SpatialDirectionalPlan.lean#L35)
* [`Space.Horizon.Shared.corridor_query`](../ThreeBody/SpatialDirectionalPlan.lean#L43)
* [`Space.Horizon.Shared.size_query`](../ThreeBody/SpatialDirectionalPlan.lean#L54)
* [`Space.Horizon.Shared.size_lookup`](../ThreeBody/SpatialDirectionalPlan.lean#L65)
* [`Space.Horizon.Shared.safe_table`](../ThreeBody/SpatialDirectionalTable.lean#L44)
* [`Space.Horizon.Shared.quadratic_table`](../ThreeBody/SpatialDirectionalTable.lean#L67)

## Exact tests on rational inputs, including collinear cases

* [`Exact.Parameters.root_product`](../ThreeBody/SpatialEnergyComparison.lean#L12)
* [`Exact.Parameters.ordinary_compare`](../ThreeBody/SpatialEnergyComparison.lean#L19)
* [`Exact.Parameters.ordinary_energy`](../ThreeBody/SpatialEnergyComparison.lean#L55)
* [`Space.Horizon.threshold_strict`](../ThreeBody/SpatialQuadraticTest.lean#L21)
* [`Space.Horizon.positive_quadratic`](../ThreeBody/SpatialQuadraticTest.lean#L38)
* [`Space.Horizon.trough_pos_iff`](../ThreeBody/SpatialQuadraticTest.lean#L52)
* [`Space.Horizon.slope_test`](../ThreeBody/SpatialQuadraticTest.lean#L62)
* [`Space.Horizon.coefficient_test`](../ThreeBody/SpatialQuadraticTest.lean#L72)
* [`Space.Enclosures.Problem.distinct`](../ThreeBody/SpatialExactWindow.lean#L19)
* [`Space.Enclosures.Problem.critical_cast`](../ThreeBody/SpatialExactWindow.lean#L25)
* [`Space.Enclosures.Problem.shift_cast`](../ThreeBody/SpatialExactWindow.lean#L47)
* [`Space.Enclosures.Problem.protected_iff`](../ThreeBody/SpatialExactWindow.lean#L60)
* [`Space.Enclosures.Problem.protected_position`](../ThreeBody/SpatialExactWindow.lean#L75)
* [`Space.Enclosures.Problem.protected_table`](../ThreeBody/SpatialExactWindow.lean#L79)
* [`Space.Enclosures.Problem.guaranteed_time`](../ThreeBody/SpatialCertifiedTime.lean#L19)
* [`Space.Enclosures.Problem.enough`](../ThreeBody/SpatialCertifiedTime.lean#L29)
* [`Space.Enclosures.Problem.certified_iff`](../ThreeBody/SpatialCertifiedTime.lean#L44)
* [`Space.Enclosures.Problem.certified_ok`](../ThreeBody/SpatialCertifiedTime.lean#L49)
* [`Space.Enclosures.TestWindow.valid`](../ThreeBody/SpatialWindowExample.lean#L18)
* [`Space.Enclosures.TestWindow.spin_zero`](../ThreeBody/SpatialWindowExample.lean#L20)
* [`Space.Enclosures.TestWindow.positive`](../ThreeBody/SpatialWindowExample.lean#L25)
* [`Space.Enclosures.TestWindow.at_limit`](../ThreeBody/SpatialWindowExample.lean#L28)
* [`Space.Enclosures.TestWindow.on_interval`](../ThreeBody/SpatialWindowExample.lean#L30)
