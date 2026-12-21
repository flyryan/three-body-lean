# Can you calculate a position at the instant of impact?

[All questions](../INDEX.md) · [Short explanation](../LIMITS.md) · [How to check](../../CHECKING.md)

The force law becomes singular as two bodies meet. Change the clock to follow the positions continuously. The search encloses time and positions together, even as the physical clock slows. Inside the lifetime this can give a position where no finite ordinary velocity exists. An upper bound on work can still be too large to use.

## [Following all three bodies through a collision](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Spatial.md)

Start with three distinct positions. The specified rule for continuing through a binary meeting gives one maximal motion. A finite endpoint requires a triple meeting. Nonzero angular momentum prevents that endpoint.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/Spatial.lean#L35)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `spatial` and replay its imports.

1. `lake build ThreeBody.Spatial`
2. `lake env leanchecker --fresh ThreeBody.Spatial`

</details>

## [What can the solver predict?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Motion.md)

Ask for a position at noon. The program gives a lower and upper bound for each coordinate, with a width you choose. The guarantee applies to times inside the motion’s lifetime.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialInputProgram.lean#L59) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#predicting-positions) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditMotion.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `prediction` and replay its imports.

1. `lake build ThreeBody.SpatialInputProgram`
2. `lake env leanchecker --fresh ThreeBody.SpatialInputProgram`

</details>

## [One series for the whole flight](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Series.md)

If two bodies meet at noon, their speeds grow without bound on approach. A power series in a second clock still lets us check their positions to a chosen tolerance.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialForecast.lean#L62) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#finding-positions-from-one-series) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditSeries.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `certificate_iff` and replay its imports.

1. `lake build ThreeBody.SpatialForecast`
2. `lake env leanchecker --fresh ThreeBody.SpatialForecast`

</details>

## [Computing the coefficients in Lean](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Arithmetic.md)

Begin with 26 transformed numbers and build the next series row from the earlier ones. The proof covers exact fractions and interval operations satisfying the stated arithmetic conditions.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceArithTable.lean#L58) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#computing-coefficients-in-lean) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditArithmetic.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `tabulate_spec` and replay its imports.

1. `lake build ThreeBody.SpaceArithTable`
2. `lake env leanchecker --fresh ThreeBody.SpaceArithTable`

</details>

## [Forecasts from transformed starting data](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Dyadic.md)

The solver can calculate successively tighter intervals using powers of two. Given valid starting coordinates, some finite search succeeds exactly for times inside the motion.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialDirectCertificate.lean#L39) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#searching-from-transformed-inputs) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditDyadic.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `stops` and replay its imports.

1. `lake build ThreeBody.SpatialDirectCertificate`
2. `lake env leanchecker --fresh ThreeBody.SpatialDirectCertificate`

</details>

## [Positions from the original starting data](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Cartesian.md)

Ask where all three bodies are, forward or backward in time. Given valid physical inputs and a time inside the lifetime, the program can return nine rational coordinates within the requested tolerance.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialInputProgram.lean#L59) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#forecasting-from-positions-and-velocities) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditCartesian.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `prediction` and replay its imports.

1. `lake build ThreeBody.SpatialInputProgram`
2. `lake env leanchecker --fresh ThreeBody.SpatialInputProgram`

</details>

## [Finding the requested time with rational arithmetic](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Search.md)

Slowing the clock at a collision makes a rounded time ambiguous. The algorithm refines both the clock interval and the position estimates until they pass a joint test.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialPacket.lean#L68) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#checking-a-rational-forecast) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditSearch.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `search_iff` and replay its imports.

1. `lake build ThreeBody.SpatialPacket`
2. `lake env leanchecker --fresh ThreeBody.SpatialPacket`

</details>

## [How far must the solver’s clock run?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Horizon.md)

With nonzero angular momentum, initial data alone bound how far the solver’s clock must run to reach a given time. Pair contacts need no advance schedule.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialHours.lean#L59) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#bounding-the-second-clock) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditHorizon.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `ahead` and replay its imports.

1. `lake build ThreeBody.SpatialHours`
2. `lake env leanchecker --fresh ThreeBody.SpatialHours`

</details>

## [Can the solver promise an answer before it starts?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Safety.md)

Even at zero angular momentum a computable lower bound on spread can stay positive through the desired time. Passing this test guarantees a lifetime long enough. Failure leaves the forecast undecided.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialExactWindow.lean#L75) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#checking-a-time-before-running-the-forecast) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditSafety.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `protected_position` and replay its imports.

1. `lake build ThreeBody.SpatialExactWindow`
2. `lake env leanchecker --fresh ThreeBody.SpatialExactWindow`

</details>

## [A position forecast with a finite budget](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Plan.md)

With nonzero angular momentum the requested time, accuracy and launch give an advance bound on the search size. The bound can be too large for a practical calculation.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialInitialBudget.lean#L64) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#evaluating-the-position-budget) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditPlan.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `before_flight` and replay its imports.

1. `lake build ThreeBody.SpatialInitialBudget`
2. `lake env leanchecker --fresh ThreeBody.SpatialInitialBudget`

</details>

## [How rounding changes a long calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Steps.md)

Restarting a series after a short step saves terms but carries old errors forward. The comparison allows errors at successive steps to reinforce each other, even across binary contact.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceTightCost.lean#L51) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#moving-the-center) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditSteps.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `tight_comparison` and replay its imports.

1. `lake build ThreeBody.SpaceTightCost`
2. `lake env leanchecker --fresh ThreeBody.SpaceTightCost`

</details>

## [Many forecast times from one calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Reuse.md)

Want positions just before and just after noon? With nonzero angular momentum, one finite coefficient table covers every time on a chosen bounded interval at the specified accuracy.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceSharedFast.lean#L62) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#reusing-the-series) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditReuse.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `all_queries` and replay its imports.

1. `lake build ThreeBody.SpaceSharedFast`
2. `lake env leanchecker --fresh ThreeBody.SpaceSharedFast`

</details>

## [Following all three bodies through a two-body collision](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Passage.md)

In six numerical tests, a series follows each possible pair through a contact in both directions of time. The Lean guarantee for a returned answer and the test executions are separate evidence.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceLocalCartesian.lean#L66) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#following-the-bodies-after-contact) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditPassage.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `physical_ok` and replay its imports.

1. `lake build ThreeBody.SpaceLocalCartesian`
2. `lake env leanchecker --fresh ThreeBody.SpaceLocalCartesian`

</details>

## [Carrying a calculation through a collision](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Crossing.md)

Move the center of a series away from a known contact, then calculate backward. Joint bounds for clock and position handle the slow passage through the meeting.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceReadTravel.lean#L40) · [Calculation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#crossing-a-collision) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditCrossing.md)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `Model.retreat_ok` and replay its imports.

1. `lake build ThreeBody.SpaceReadTravel`
2. `lake env leanchecker --fresh ThreeBody.SpaceReadTravel`

</details>

## [How much work does a three-body forecast take?](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Prediction.md)

A single position can be estimated without printing a list of earlier close passes. The existence of a finite accuracy certificate leaves open how practical the cost estimates in the drafts are.

[Lean theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialForecast.lean#L62)

<details>
<summary>Run the Lean check</summary>

From [your checkout](../../CHECKING.md#checking-one-main-theorem), check the file containing `certificate_iff` and replay its imports.

1. `lake build ThreeBody.SpatialForecast`
2. `lake env leanchecker --fresh ThreeBody.SpatialForecast`

</details>
