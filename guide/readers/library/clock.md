<a name="can-you-calculate-a-position-at-the-instant-of-impact"></a>

# Continuation and finite-time prediction

[Index](../INDEX.md) · [Results](../LIMITS.md) · [Verification](../../CHECKING.md)

The regularized clock is strictly increasing even though the derivative of physical time with respect to it vanishes at a binary collision. Enclosing both the clock and the motion avoids division by that derivative.

<a name="following-all-three-bodies-through-a-collision"></a>

## [Maximal continuation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Spatial.md)

From any three distinct initial positions and finite velocities there is a unique maximal motion under the prescribed binary continuation law. A finite endpoint entails total collision. Nonzero angular momentum gives existence for all time.

[`spatial`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/Spatial.lean#L35) · [`ThreeBody.Spatial`](../../CHECKING.md#checking-one-main-theorem)

<a name="what-can-the-solver-predict"></a>

## [Coordinate enclosures](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Motion.md)

At an interior date the forecast gives upper and lower bounds for each position coordinate at the requested precision. The certificate and a specific implementation have separate checks.

[`prediction`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialInputProgram.lean#L59) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#predicting-positions) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditMotion.md) · [`ThreeBody.SpatialInputProgram`](../../CHECKING.md#checking-one-main-theorem)

<a name="one-series-for-the-whole-flight"></a>

## [A series valid through binary collisions](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Series.md)

A series in regularized time permits position estimates at a collision even though the colliding bodies have no finite velocity there.

[`certificate_iff`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialForecast.lean#L62) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#finding-positions-from-one-series) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditSeries.md) · [`ThreeBody.SpatialForecast`](../../CHECKING.md#checking-one-main-theorem)

<a name="computing-the-coefficients-in-lean"></a>

## [Recursion for the coefficients](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Arithmetic.md)

The 26 transformed state variables determine the next series coefficient from previous ones. The proof covers exact rational arithmetic and interval operations satisfying the specified bounds.

[`tabulate_spec`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceArithTable.lean#L58) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#computing-coefficients-in-lean) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditArithmetic.md) · [`ThreeBody.SpaceArithTable`](../../CHECKING.md#checking-one-main-theorem)

<a name="forecasts-from-transformed-starting-data"></a>

## [Dyadic data in regularized coordinates](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Dyadic.md)

From admissible transformed initial data the dyadic search succeeds at some finite stage exactly for dates inside the maximal interval.

[`stops`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialDirectCertificate.lean#L39) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#searching-from-transformed-inputs) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditDyadic.md) · [`ThreeBody.SpatialDirectCertificate`](../../CHECKING.md#checking-one-main-theorem)

<a name="positions-from-the-original-starting-data"></a>

## [Cartesian initial data](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Cartesian.md)

For a valid physical input and a date inside the maximal interval, in either time direction, nine rational coordinates approximate the positions to any prescribed tolerance.

[`prediction`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialInputProgram.lean#L59) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#forecasting-from-positions-and-velocities) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditCartesian.md) · [`ThreeBody.SpatialInputProgram`](../../CHECKING.md#checking-one-main-theorem)

<a name="finding-the-requested-time-with-rational-arithmetic"></a>

## [Simultaneous time and position bounds](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Search.md)

The rational search refines bounds for physical time and for the coordinate values together. The final test accommodates vanishing clock derivative.

[`search_iff`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialPacket.lean#L68) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#checking-a-rational-forecast) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditSearch.md) · [`ThreeBody.SpatialPacket`](../../CHECKING.md#checking-one-main-theorem)

<a name="how-far-must-the-solvers-clock-run"></a>

## [A bound on regularized time](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Horizon.md)

For nonzero angular momentum, the initial data bound how much regularized time suffices to reach a given physical date. No collision schedule is assumed.

[`ahead`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialHours.lean#L59) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#bounding-the-second-clock) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditHorizon.md) · [`ThreeBody.SpatialHours`](../../CHECKING.md#checking-one-main-theorem)

<a name="can-the-solver-promise-an-answer-before-it-starts"></a>

## [A sufficient existence test at zero angular momentum](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Safety.md)

Positivity of a computable lower bound on inertia up to the requested date guarantees existence there. A nonpositive bound is inconclusive.

[`protected_position`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialExactWindow.lean#L75) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#checking-a-time-before-running-the-forecast) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditSafety.md) · [`ThreeBody.SpatialExactWindow`](../../CHECKING.md#checking-one-main-theorem)

<a name="a-position-forecast-with-a-finite-budget"></a>

## [An a priori bound on the search](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Plan.md)

For nonzero angular momentum there is an explicit bound in terms of the initial state, date and precision. The bound can exceed practical computing resources.

[`before_flight`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialInitialBudget.lean#L64) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#evaluating-the-position-budget) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditPlan.md) · [`ThreeBody.SpatialInitialBudget`](../../CHECKING.md#checking-one-main-theorem)

<a name="how-rounding-changes-a-long-calculation"></a>

## [Propagation of rounding error](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Steps.md)

When a series is recentered after each step, the comparison allows successive errors to reinforce one another, including across binary collisions.

[`tight_comparison`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceTightCost.lean#L51) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#moving-the-center) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditSteps.md) · [`ThreeBody.SpaceTightCost`](../../CHECKING.md#checking-one-main-theorem)

<a name="many-forecast-times-from-one-calculation"></a>

## [A common table for an interval](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Reuse.md)

For nonzero angular momentum, a single finite coefficient table gives the prescribed accuracy throughout a bounded interval of physical dates.

[`all_queries`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceSharedFast.lean#L62) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#reusing-the-series) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditReuse.md) · [`ThreeBody.SpaceSharedFast`](../../CHECKING.md#checking-one-main-theorem)

<a name="following-all-three-bodies-through-a-two-body-collision"></a>

## [Numerical tests at collisions](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Passage.md)

Six computations treat each possible pair in both time directions. The Lean guarantee for a returned certificate is distinct from these test executions.

[`physical_ok`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceLocalCartesian.lean#L66) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#following-the-bodies-after-contact) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditPassage.md) · [`ThreeBody.SpaceLocalCartesian`](../../CHECKING.md#checking-one-main-theorem)

<a name="carrying-a-calculation-through-a-collision"></a>

## [Recentring at an ordinary instant](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Crossing.md)

Starting from a known binary collision, the calculation moves the series centre to a regular instant and evaluates backwards. Joint time and position bounds control the return to the collision.

[`Model.retreat_ok`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceReadTravel.lean#L40) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#crossing-a-collision) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditCrossing.md) · [`ThreeBody.SpaceReadTravel`](../../CHECKING.md#checking-one-main-theorem)

<a name="how-much-work-does-a-three-body-forecast-take"></a>

## [Cost of one position estimate](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Prediction.md)

A finite position certificate need not list the preceding close encounters. Practical complexity of the proposed cost bounds remains open.

[`certificate_iff`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialForecast.lean#L62) · [`ThreeBody.SpatialForecast`](../../CHECKING.md#checking-one-main-theorem)
