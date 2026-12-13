# Which claims does Lean check?

[Project](../README.md) · [Run the checks](Verification.md) · [Axiom audit](../Audit.lean) · [Other findings](../README.md#all-findings)

A **definition** spells out which motions or paths count. A **theorem** proves a claim about them. The first links in each section lead to the definitions, followed by the results. Each link opens the declaration itself. Its surrounding section supplies any shared variables and assumptions.

The index includes every declaration in the [axiom audit](../Audit.lean). Many are intermediate steps in a single proof. The full library also contains supporting lemmas. The [script](../verify.sh) compiles them and separately replays all local modules. None of those checks establishes priority or equivalence to an informal statement in a paper.

## 1. Direct collapse

Start with [three positive masses and the gravitational constant](../ThreeBody/Masses.lean#L57), [the accelerations of the three labeled bodies](../ThreeBody/PhysicalForces.lean#L53), [noncollinearity](../ThreeBody/PhysicalForces.lean#L19), [a direct fall in physical time](../ThreeBody/Incoming.lean#L22) and [the starting velocities](../ThreeBody/Incoming.lean#L33). The time starts at the ordinary triangle. The three position limits coincide at the final time. Velocities have limits at the starting end. The space has compact closed balls and a real inner product, as in two and three dimensions.

| Prescribed quantity | Conclusion | Lean |
| --- | --- | --- |
| Any positive time | Exactly one launch | [`physical_time`](../ThreeBody/PhysicalLaunch.lean#L22) |
| Vary the triangle and time | Continuous dependence of launch velocities | [`physical_graph`](../ThreeBody/PhysicalLaunch.lean#L89) |
| [Energy](../ThreeBody/PhysicalData.lean#L55) at least zero | Exactly one launch and time | [`physical_energy`](../ThreeBody/PhysicalLaunch.lean#L51) |
| [Inward dilation](../ThreeBody/PhysicalData.lean#L49) at least zero | Exactly one launch and time | [`physical_dilation`](../ThreeBody/PhysicalLaunch.lean#L58) |
| Both numbers, any signs | At most one launch and time | [`Collapse.measure_unique`](../ThreeBody/LaunchReadings.lean#L52) |
| A proposed energy, of either sign | A direct launch exists exactly when the energy is at least the minimum for this triangle | [`Placement.range_iff`](../ThreeBody/DirectRange.lean#L59) |
| Energy strictly between the minimum and zero | At least two launches with different times for every starting triangle | [`Placement.two_launches`](../ThreeBody/DirectRange.lean#L50) |
| Vary the starting triangle | The minimum energy varies continuously | [`Placement.leastEnergy_cont`](../ThreeBody/EnergyFloor.lean#L69) |

The [equivalence theorem](../ThreeBody/RestoreFall.lean#L77) converts this problem to [a two-column path](../ThreeBody/Flight.lean#L21) in reverse time with [a prescribed endpoint velocity](../ThreeBody/FlightExists.lean#L91). The proof checks the equations in both directions. At time zero [the physical velocity](../ThreeBody/LaunchReadings.lean#L22) and [the rate of change of size](../ThreeBody/LaunchReadings.lean#L31) agree with the right derivatives.

The [argument](DirectCollapse.md) uses classical existence. It supplies no general algorithm for computing the velocity or recognizing a candidate from rounded coordinates. For a range of negative energies the [exact count](#11-exactly-two-direct-launches) follows from a test on the initial data.

## 2. Starting velocities and time to collision

The [initial-state tests](StartingData.md) allow earlier alignments. Read [`Sundman.ordinary`](../ThreeBody/TotalApproach.lean#L18), [`Sundman.Pieces`](../ThreeBody/RegularPieces.lean#L17), [`Sundman.Extends`](../ThreeBody/TotalApproach.lean#L22), [`Sundman.Total`](../ThreeBody/TotalApproach.lean#L30) and [`Sundman.EventuallyCollides`](../ThreeBody/Sundman.lean#L91) for the precise rules at two-body encounters.

| What is checked? | Lean |
| --- | --- |
| Is the given initial velocity the derivative of the actual path? | [`Sundman.Total.starting_velocity`](../ThreeBody/TotalApproach.lean#L65) |
| Do ordinary solutions and direct falls qualify? | [`Sundman.classical`](../ThreeBody/ClassicalFall.lean#L46), [`Sundman.of_direct`](../ThreeBody/ClassicalFall.lean#L87) |
| What is conserved? | [`Sundman.Total.conservation`](../ThreeBody/TotalApproach.lean#L98), [`Sundman.Total.momentum`](../ThreeBody/TotalApproach.lean#L114) |
| What rules out total collision without a simulation? | [`Sundman.exclude_spin`](../ThreeBody/Sundman.lean#L94), [`Sundman.exclude_outward`](../ThreeBody/Sundman.lean#L99), [`Sundman.exclude_slow`](../ThreeBody/RadialBound.lean#L94) |
| What follows from the equilateral minimum of the potential? | [`Sundman.minimum`](../ThreeBody/ShapeMinimum.lean#L77), [`Sundman.Total.radial_bound`](../ThreeBody/RadialBound.lean#L81) |
| Is there a necessary and sufficient test at nonnegative energy for an equilateral triangle? | [`Sundman.equilateral_test`](../ThreeBody/Equilateral.lean#L84), [`Sundman.equilateral_energy`](../ThreeBody/Equilateral.lean#L94) |
| How early and how late can the collision happen at those energies? | [`Sundman.Total.earliest`](../ThreeBody/CollapseClock.lean#L80), [`Sundman.Total.latest`](../ThreeBody/CollapseClock.lean#L67), [`Sundman.Total.parabolic_clock`](../ThreeBody/ParabolicClock.lean#L48) |
| What happens to a launch that reaches collision at exactly one sixth of a time unit? | [`UnitTriangle.exact_launch`](../ThreeBody/UnitTriangle.lean#L97), [`UnitTriangle.perturbed`](../ThreeBody/UnitTriangle.lean#L72) |
| Which parts of the scalene three-launch calculation are formal? | [`Scalene.direct`](../ThreeBody/Scalene.lean#L27), [`Scalene.spins`](../ThreeBody/Scalene.lean#L44), [`Scalene.rounded`](../ThreeBody/Scalene.lean#L49) |

## 3. First alignment

The [common mass and gravitational constant](../ThreeBody/EqualUnits.lean#L18) can be any positive numbers. The [equations](../ThreeBody/Eject.lean#L21) start all three bodies at one point and impose zero energy and a noncollinear triangle in the interior. The [shape](../ThreeBody/MeasuredShape.lean#L26) uses only the labeled distances. [A history](../ThreeBody/ProjectEjection.lean#L81) ends at its first [lineup](../ThreeBody/Eject.lean#L31). The [five conclusions](../ThreeBody/PhysicalAlignment.lean#L23) and [disk map](../ThreeBody/PhysicalAlignment.lean#L51) use fractions of physical time. The disk describes one hemisphere of labeled triangle shapes.

| Question | Lean |
| --- | --- |
| Does a nonconstant triangle reach a line in finite time? | [`Uniform.Eject.first`](../ThreeBody/PhysicalFirst.lean#L51) |
| Is each possible first lineup realized by a unique history? | [`Uniform.planar_line`](../ThreeBody/PhysicalLineup.lean#L73), [`Uniform.spatial_line`](../ThreeBody/PhysicalLineup.lean#L77) |
| Does this include a lineup with two bodies at the same position? | [`Uniform.planar_binary`](../ThreeBody/BinaryLineup.lean#L55), [`Uniform.spatial_binary`](../ThreeBody/BinaryLineup.lean#L58), [`Uniform.same_pairs`](../ThreeBody/BinaryLineup.lean#L41) |
| Can two different histories have the same labeled shape? | [`Uniform.Alignment.cross`](../ThreeBody/PhysicalLineup.lean#L83) |
| Does an intermediate shape fix the history and elapsed fraction? | [`Shapes.unique_interior`](../ThreeBody/History.lean#L107) |
| Do all five statements hold in the plane and in space? | [`Uniform.planar`](../ThreeBody/PhysicalAlignment.lean#L44), [`Uniform.spatial`](../ThreeBody/PhysicalAlignment.lean#L47) |
| Is the correspondence continuous with continuous inverse on the whole closed disk? | [`Uniform.planar_disk`](../ThreeBody/PhysicalAlignment.lean#L66), [`Uniform.spatial_disk`](../ThreeBody/PhysicalAlignment.lean#L70) |

[`Uniform.observed_iff`](../ThreeBody/RestoreEjection.lean#L73) proves equality of the physical and reduced families of histories. Read [the normalized formulation](../ThreeBody/Conjecture50.lean#L66), [its definition of history](../ThreeBody/History.lean#L23) and [the normalized planar disk result](../ThreeBody/DiskHomeo.lean#L163) for the underlying argument. The [review note](FirstAlignment.md#review-boundary) explains the choice of hemisphere, the treatment of binary endpoints and the comparison with Hsiang and Straume’s statement.

## 4. Euler’s straight path

Read [admissible paths](../ThreeBody/Physical.lean#L28), [the free-time comparison](../ThreeBody/Physical.lean#L36) and [finite action](../ThreeBody/Action.lean#L124). The outer and middle masses are positive. The candidate is a balanced ejection, the energy parameter is nonnegative, and there is a transverse direction in which to vary the path. Competitors can change duration.

| Question | Lean |
| --- | --- |
| Can we find a balanced shape for any ordered mass triple? | [`Masses.exists_euler`](../ThreeBody/Masses.lean#L76), [`Masses.every_mass`](../ThreeBody/Masses.lean#L107) |
| Does the path satisfy the relative Newton equations? | [`Masses.newton`](../ThreeBody/Newton.lean#L118) |
| What is the test for arbitrary masses? | [`Gaps.all_energies`](../ThreeBody/Clock.lean#L153) |
| With unit outer masses, where is the threshold? | [`Outer.sharp`](../ThreeBody/Symmetric.lean#L82) |
| How can one lower the cost below the threshold? | [`Euler.destabilize`](../ThreeBody/Necessity.lean#L82) |

The [proof](Euler.md) defines the two coefficients in the inequality. The [literature note](References.md) describes the earlier isosceles result.

## 5. Seven close passes

**Lean checks the [integer data and the counting criterion](Seven.md).** The reported trajectories have no full Lean certificate. The [physical events](../ThreeBody/SevenCount.lean) are defined by local minima below the distance cutoff in the open time interval.

| What is checked? | Lean |
| --- | --- |
| Can the original family have a total collision at a nonzero multiplier? | [`Seven.spin_value`](../ThreeBody/SevenVelocity.lean#L28), [`Seven.exclude`](../ThreeBody/SevenVelocity.lean#L37) |
| How far from zero is angular momentum across the 22 input intervals? | [`Seven.Neighborhood`](../ThreeBody/SevenNeighborhood.lean#L20), [`Seven.Neighborhood.margin`](../ThreeBody/SevenNeighborhood.lean#L71), [`Seven.Neighborhood.exclude`](../ThreeBody/SevenNeighborhood.lean#L104) |
| What are the exact coefficients and run intervals? | [`Seven.data`](../ThreeBody/SevenData.lean#L196), [`Seven.digits`](../ThreeBody/SevenDigits.lean#L26) |
| Do the time and distance intervals keep their order and identify the closest pass? | [`Seven.windows`](../ThreeBody/SevenTable.lean#L28), [`Seven.table`](../ThreeBody/SevenTable.lean#L39) |
| At the original velocities, does each formula interval fit inside both reported boxes with the displayed rounding? | [`Seven.nominal`](../ThreeBody/SevenTable.lean#L56), [`Seven.compatible`](../ThreeBody/SevenTable.lean#L63) |
| Do the bracket tests imply a single minimum? | [`Seven.Bracket.one_minimum`](../ThreeBody/SevenMinimum.lean#L87), [`Seven.Bracket.residual`](../ThreeBody/SevenMinimum.lean#L93) |
| What inequalities would certify a count for the physical system? | [`Seven.Cover`](../ThreeBody/SevenCount.lean#L45), [`Seven.Cover.exhaustive`](../ThreeBody/SevenCount.lean#L73), [`Seven.Cover.seven`](../ThreeBody/SevenCount.lean#L100) |

A [complete cover](Seven.md#what-would-prove-that-no-encounter-was-missed) remains to be proved from the physical input. The count is conditional on that premise.

## 6. Work and precision for the seven-pass search

The [work estimate](EncounterBudget.md) is conditional on [`Seven.Plan.Scan`](../ThreeBody/SevenScan.lean#L31). It assumes the numerical bounds for the transformed trajectories. The public [coefficient file](data/response_cube.json) and [separate arithmetic check](data/check_readings.py) concern the 22 independent changes to the input.

| What is checked? | Lean |
| --- | --- |
| How are the degree, precision, probe and product counts computed? | [`Seven.Plan.degree`](../ThreeBody/SevenPlan.lean#L16), [`Seven.Plan.precision`](../ThreeBody/SevenPlan.lean#L17), [`Seven.Plan.products_eq`](../ThreeBody/SevenPlan.lean#L55), [`Seven.Plan.growth`](../ThreeBody/SevenPlan.lean#L72) |
| How large can the rounding error be? | [`Seven.Plan.evaluation`](../ThreeBody/SevenAccuracy.lean#L61), [`Seven.Plan.readout`](../ThreeBody/SevenAccuracy.lean#L73), [`Seven.Plan.endpoint_error`](../ThreeBody/SevenOutput.lean#L18) |
| Can the search stop when the sign is uncertain? | [`Seven.Plan.narrow`](../ThreeBody/SevenBisect.lean#L25), [`Seven.Plan.narrow_bound`](../ThreeBody/SevenBisect.lean#L37), [`Seven.Plan.Cell.result`](../ThreeBody/SevenRefine.lean#L66) |
| Can extra cells pass the endpoint tests? | [`Seven.Plan.Crossing.event`](../ThreeBody/SevenGrid.lean#L79), [`Seven.Plan.Scan.accepted`](../ThreeBody/SevenScan.lean#L50), [`Seven.Plan.Scan.accepted_count`](../ThreeBody/SevenScan.lean#L62) |
| What does the combined theorem say at 40 bits? | [`Seven.Plan.Scan.forty_bits`](../ThreeBody/SevenOutput.lean#L64), [`Seven.Plan.Scan.separated`](../ThreeBody/SevenOutput.lean#L49) |
| What follows from the reported sums of coefficients and real error bounds? | [`Seven.Cube.of_coefficients`](../ThreeBody/SevenCube.lean#L99), [`Seven.Cube.entries`](../ThreeBody/SevenCube.lean#L123), [`Seven.Cube.table`](../ThreeBody/SevenCube.lean#L139) |

## 7. Measurements and reconstruction

The [measurement guide](Measurements.md) separates the exact derivatives along a direct fall from the conditional inverse problem for a seven-pass record.

| What is checked? | Lean |
| --- | --- |
| What is measured at the initial instant? | [`Trace.inertia`](../ThreeBody/MomentTrace.lean#L19), [`Trace.slope`](../ThreeBody/MomentTrace.lean#L20), [`Trace.curvature`](../ThreeBody/MomentTrace.lean#L22), [`Trace.first`](../ThreeBody/MomentTrace.lean#L25), [`Trace.second`](../ThreeBody/MomentTrace.lean#L31) |
| Can one or both derivatives identify a direct launch? | [`Trace.direct_unique`](../ThreeBody/MomentTrace.lean#L74), [`Trace.by_slope`](../ThreeBody/TraceLaunch.lean#L51), [`Trace.by_curvature`](../ThreeBody/TraceLaunch.lean#L56), [`Trace.below_threshold`](../ThreeBody/TraceLaunch.lean#L64) |
| Which estimates would make twelve measurements sufficient? | [`Recovery.Certificate`](../ThreeBody/ReadingInverse.lean#L30), [`Recovery.Certificate.inverse`](../ThreeBody/ReadingInverse.lean#L49), [`Recovery.AllSelections`](../ThreeBody/ReadingErrors.lean#L14) |
| What if a pair of readings is missing or one reading is bad? | [`Recovery.AllSelections.two_missing`](../ThreeBody/ReadingErrors.lean#L61), [`Recovery.AllSelections.one_bad`](../ThreeBody/ReadingErrors.lean#L67), [`Recovery.small_box`](../ThreeBody/ReadingErrors.lean#L83) |
| When would two errors allow multiple explanations? | [`Recovery.ambiguous`](../ThreeBody/ReadingErrors.lean#L94) |

## 8. The change from three launches to one

[Guide and scope](CollisionCounts.md) · [Technical argument](drafts/first_lobe.md)

* [Peak and curvature](../ThreeBody/Peak.lean) and [changes with energy](../ThreeBody/HeightWindow.lean) lead to the [count for the return window](../ThreeBody/LobeCount.lean).
* The [physical correspondence](../ThreeBody/LaunchCount.lean) is a hypothesis. Its three parts are soundness, completeness and distinctness of the indirect velocities.
* [Whole-window error](../ThreeBody/TurnError.lean), [tangent bounds](../ThreeBody/TangentBounds.lean) and [changes of log radius](../ThreeBody/LogRadius.lean) imply an [error bound for three samples](../ThreeBody/ThreeReadings.lean). See the [exact rational endpoints](../ThreeBody/CriticalInterval.lean) and the [application to a base-one triangle](../ThreeBody/LowTriangle.lean).

## 9. Repeated crossings and joining passages

[Guide and scope](PeriodicMotion.md) · [Technical argument](drafts/zero_momentum_words.md)

* [Adjacent pair cancellation](../ThreeBody/Cancellation.lean) and [the block formula](../ThreeBody/PassageWords.lean) apply to arbitrary finite strings. They are independent of any claim about orbits.
* The [uniform contraction theorem](../ThreeBody/Simultaneous.lean) gives a [match of neighboring passages](../ThreeBody/BlockMatching.lean) given [bounds on their derivatives and images](../ThreeBody/PassageBalls.lean). [Assembling the complete record](../ThreeBody/JoinedPassages.lean) requires a realization of the individual passages.

## 10. Observation times and probability

* [The formula and forbidden residues](../ThreeBody/ClockResidues.lean) give [exactly nine surviving centers](../ThreeBody/ClockCount.lean). [Phase arithmetic](../ThreeBody/ClockPhase.lean) separates [entire intervals](../ThreeBody/ProbeSeparation.lean) around the centers.
* [The distance tests](../ThreeBody/ProbeGeometry.lean) and [interval lengths](../ThreeBody/ProbeEvents.lean) give [bounds on the no-visit probability](../ThreeBody/ProbeProbability.lean) under the stated error assumptions. See the [worked example](Uncertainty.md#a-worked-example) for the limits of this result.

## 11. Exactly two direct launches

The [proof](TwoLaunches.md) requires a noncollinear start. Set $`x=H\sqrt{I_0}/\kappa`$ for energy $`-H<0`$. The [cutoff](../ThreeBody/ShortAngle.lean#L64) exceeds 0.82.

| Question | Lean |
| --- | --- |
| Which durations are impossible even with earlier lineups? | [Reference motion](../ThreeBody/KeplerArc.lean), [comparison at the singular endpoint](../ThreeBody/KeplerEndpoint.lean#L102), [excluded interval](../ThreeBody/KeplerTimes.lean#L95) |
| Why is there a direct launch on each side of the gap for $`0<x<1`$? | [Energy at the midpoint](../ThreeBody/NegativeLaunch.lean#L20), [existence](../ThreeBody/NegativeLaunch.lean#L55) |
| Why is the early launch unique below and at the cutoff? | [Dilation](../ThreeBody/EarlyCollapse.lean#L66), [ordering](../ThreeBody/ShortBranch.lean#L47), [early uniqueness](../ThreeBody/EarlyCollapse.lean#L72) |
| Why is there at most one late launch? | [Clock change](../ThreeBody/ActionClock.lean#L77), [comparison](../ThreeBody/TrialValue.lean#L106), [minimum test](../ThreeBody/ActionMinimum.lean#L90), [two trips](../ThreeBody/LateLaunch.lean#L68), [late uniqueness](../ThreeBody/TwoNegative.lean#L45) |
| Is this a count of physical velocities with time free? | [Exactly two time and velocity pairs](../ThreeBody/TwoNegative.lean#L62), [cardinality under the rational test](../ThreeBody/TwoNegative.lean#L93) |
| Can the launches start in opposite directions? | [Exact example data](../ThreeBody/UnequalData.lean#L19), [gap](../ThreeBody/UnequalLaunch.lean#L19), [two signs and full count](../ThreeBody/UnequalLaunch.lean#L62) |

## 12. Direct collapse from an equilateral triangle

The [guide](RadialLaunches.md) gives the test and a worked example. All masses can differ.

| Question | Lean |
| --- | --- |
| Which direct launches are radial? | [Shape comparison](../ThreeBody/ShapeDrift.lean#L49), [equality](../ThreeBody/ShapeLock.lean#L39), [equivalence](../ThreeBody/EquilateralOnly.lean#L49) |
| Can the starting data decide the question? | [Radial velocities](../ThreeBody/RadialDecision.lean#L44), [relative rest](../ThreeBody/RadialDecision.lean#L59), [equilateral triangle](../ThreeBody/RadialDecision.lean#L73) |
| How soon can all three meet, allowing lineups? | [Lower bound](../ThreeBody/PhysicalClock.lean#L44), [equality](../ThreeBody/PhysicalClock.lean#L53), [strict exclusion](../ThreeBody/StrictSize.lean#L37) |
| How many direct launches fit? | [Every energy](../ThreeBody/LaunchCounts.lean#L43), [every second derivative](../ThreeBody/LaunchCounts.lean#L80), [other triangles at the reference energy](../ThreeBody/StrictSize.lean#L94) |
| What are the velocities and times? | [Signed rates](../ThreeBody/RadialFormula.lean#L67), [relative rest](../ThreeBody/UnitNegative.lean#L82), [inward](../ThreeBody/UnitNegative.lean#L95), [outward](../ThreeBody/UnitNegative.lean#L103) |

## 13. Shape change during direct collapse

The [shape guide](ShapeRate.md) defines the measurement in ordinary coordinates and works through an exact example.

| Question | Lean |
| --- | --- |
| What does a single observation tell us? | [Normalized area](../ThreeBody/TriangleScore.lean#L22), [side readings](../ThreeBody/ScoreDerivative.lean#L21), [necessary sign](../ThreeBody/ShapeGain.lean#L59) |
| What happens along a direct fall? | [Right derivative](../ThreeBody/RoundFall.lean#L59), [monotonicity](../ThreeBody/RoundFall.lean#L77), [strict improvement](../ThreeBody/RoundFall.lean#L89) |
| How fast must the shape change? | [Force bound](../ThreeBody/PhysicalShapeForce.lean#L93), [singular end](../ThreeBody/ShapeComparisonRate.lean#L99), [general energy](../ThreeBody/ShapeLaunch.lean#L71), [nonpositive energy](../ThreeBody/ShapeLaunch.lean#L78) |
| Can we bound the shape later on? | [Sufficient exponent](../ThreeBody/ShapeExponent.lean#L16), [power bound](../ThreeBody/ShapeDecay.lean#L84), [side ratios](../ThreeBody/ShapeLimit.lean#L89), [disk coordinates](../ThreeBody/ShapeLimit.lean#L97) |
| Does speed add anything to the sign test? | [Exact excess](../ThreeBody/SlowTriangle.lean#L69), [rejected launch](../ThreeBody/SlowTriangle.lean#L94), [all sides shorten](../ThreeBody/SlowTriangle.lean#L107), [two valid alternatives](../ThreeBody/SlowTriangle.lean#L118) |

## 14. Exact launch tests and counts

[Run the program](ExactLaunch.md) · [Interpret the conditions](StartingData.md) · [Command-line interface](../RunLaunch.lean)

* [Rational inputs](../ThreeBody/ExactGeometry.lean), [physical observables](../ThreeBody/ExactReadings.lean), [exact comparisons](../ThreeBody/ExactSign.lean#L30) and [energy](../ThreeBody/ExactEnergy.lean#L26).
* [Inward speed at equality](../ThreeBody/RadialEquality.lean#L65), [shape speed](../ThreeBody/ExactThresholds.lean#L81), [correctness of every verdict](../ThreeBody/Assess.lean#L16), [complete classes](../ThreeBody/Assess.lean#L34) and [remaining cases](../ThreeBody/Assess.lean#L25).
* [Count rule](../ThreeBody/CountDecision.lean#L69), [level given by velocities](../ThreeBody/ExactCount.lean#L21), [level given as a number](../ThreeBody/ExactCount.lean#L79) and [examples](../ThreeBody/ExactExamples.lean).

## 15. Which way the sides turn

[Guide to the geometry](Turning.md) · [Stronger speed inequality](ShapeRate.md#when-the-speed-test-gets-stronger)

| Question | Proofs |
| --- | --- |
| How do the pair quantities evolve? | [Zero angular momentum](../ThreeBody/PairSpin.lean), [acceleration](../ThreeBody/PairForce.lean), [differential equations](../ThreeBody/PairArc.lean#L69) |
| How does the limiting shape constrain the launch? | [Limit](../ThreeBody/PairLimit.lean#L42), [threshold](../ThreeBody/PairThreshold.lean#L32), [comparison](../ThreeBody/PairBarrier.lean#L48) |
| What can we test on each side? | [General rule](../ThreeBody/MiddleDirection.lean#L41), [middle side](../ThreeBody/MiddleDirection.lean#L54), [all six labelings](../ThreeBody/ExactDirection.lean) |
| Which speeds can we exclude at once? | [Ratio bound](../ThreeBody/SharpLaunch.lean#L51), [exact radicals](../ThreeBody/MixedRoots.lean#L17), [one interval](../ThreeBody/SpeedInterval.lean#L55), [all real multipliers](../ThreeBody/TurnExamples.lean#L32) |

## 16. Side ordering from rest

[First lineup](FirstMiddle.md) · [Early crossing](SideOrdering.md) · [Numerical check](../checks/verify_side_order.py)

| Question | Proofs |
| --- | --- |
| What is a release and what is preserved? | [Newtonian motion](../ThreeBody/NewtonDrop.lean#L49), [uniqueness](../ThreeBody/DropUnique.lean#L42), [side comparisons](../ThreeBody/OrderingIff.lean#L23) |
| Which masses guarantee preservation? | [One pair](../ThreeBody/OrderingIff.lean#L67), [all pairs](../ThreeBody/OrderingIff.lean#L79), [an unequal-mass sufficient condition](../ThreeBody/DropOrder.lean#L46) |
| How close can a crossing be to the start? | [Equal arms](../ThreeBody/SideDifference.lean#L59), [uniform time](../ThreeBody/LocalFlow.lean#L17), [sign change](../ThreeBody/Reversal.lean#L46), [actual scalene examples](../ThreeBody/ShiftApex.lean#L60) |
| Can we see it with fixed rational inputs? | [Existence](../ThreeBody/BoxCrossing.lean#L19), [curvature](../ThreeBody/BoxCurvature.lean#L58), [unique crossing](../ThreeBody/BoxCrossing.lean#L44) |
| Which body is in the middle at first alignment? | [Motion through the endpoint](../ThreeBody/FirstLine.lean#L19), [middle body](../ThreeBody/LineGeometry.lean#L15), [classification](../ThreeBody/LongestSide.lean#L61) |
| Can the longest side change permanently before the lineup? | [No second exchange](../ThreeBody/NoReturn.lean#L57), [explicit family](../ThreeBody/Nudge.lean#L51), [open sets](../ThreeBody/Nudge.lean#L62) |
| Why does the motion reach a regular lineup? | [Deadline](../ThreeBody/TriangleDeadline.lean#L75), [distance bound](../ThreeBody/SpinClearance.lean#L55), [continuation](../ThreeBody/Arrival.lean#L17) |
| Does the order hold through the exact endpoint? | [Equal masses](../ThreeBody/EqualFirst.lean#L76), [classification including existence](../ThreeBody/LongestSide.lean#L83) |

## 17. Recovering a release from its first lineup

[Guide](BrakeMap.md) · [Release assumptions](../ThreeBody/BrakeContact.lean#L22) · [First lineup](../ThreeBody/FirstContact.lean#L19) · [Domain and distance record](../ThreeBody/BrakeMap.lean#L43)

| Question | Lean |
| --- | --- |
| Does every triangle released from rest reach its first lineup? | [Existence](../ThreeBody/FirstContact.lean#L26) · [Uniqueness](../ThreeBody/FirstContact.lean#L56) |
| How can the proof compare two trajectories at a collision? | [Displacement](../ThreeBody/BrakeAction.lean#L55) · [Limit](../ThreeBody/BrakeEndpoint.lean#L44) · [Comparison](../ThreeBody/BrakeComparison.lean#L48) |
| Can two falls reach the same record at different times? | [Order by energy](../ThreeBody/BrakeInverse.lean#L54) · [Same time](../ThreeBody/BrakeInverse.lean#L64) |
| What does the final record determine at fixed energy? | [Time and distances](../ThreeBody/BrakeInverse.lean#L78) · [Whole motion](../ThreeBody/ReleaseCongruence.lean#L70) · [Injective map](../ThreeBody/BrakeMap.lean#L88) |
| Which releases end in a triple collision at first contact? | [Equilateral criterion](../ThreeBody/BrakeTriple.lean#L45) · [Zero record](../ThreeBody/BrakeTriple.lean#L57) |
| Does inertia keep decreasing through impact? | [Strict decrease](../ThreeBody/BrakeContact.lean#L69) · [Final derivative](../ThreeBody/BrakeSize.lean#L25) |

The forward map is [continuous for every choice of masses](../ThreeBody/FirstContinuity.lean#L58), including when the limiting release ends in a collision. The proof controls [the time](../ThreeBody/ReleaseTime.lean#L46) and [the actual positions](../ThreeBody/Landing.lean#L53) separately.

## 18. The time to the next lineup

[Guide](LineupTime.md) · [Newtonian motion and zero angular momentum](../ThreeBody/FreeMotion.lean#L21) · [Energy convention](../ThreeBody/PhysicalData.lean#L55)

| Claim | Lean |
| --- | --- |
| A negative-energy motion with zero angular momentum must line up within an explicit time | [Duration](../ThreeBody/FreeTimer.lean#L62) · [Lineup](../ThreeBody/LineByEnergy.lean#L20) · [Velocity-dependent bound](../ThreeBody/FreeTimer.lean#L51) |
| Starting from rest halves the bound, including singular endpoints | [Contact time](../ThreeBody/ReleaseTimer.lean#L41) · [Existence](../ThreeBody/LineByEnergy.lean#L44) |
| The new mass factor gives a smaller limit exactly for unequal masses | [Inequality](../ThreeBody/TimeComparison.lean#L18) · [Strictness](../ThreeBody/TimeComparison.lean#L27) |
| The ratio of the bounds is below the square root of two and can come arbitrarily close | [Upper bound](../ThreeBody/FactorRange.lean#L45) · [Limit](../ThreeBody/FactorLimit.lean#L44) |
| The reduction exceeds 29.1% for masses 1, 1 and 0.001 at energy −1 | [Exact comparison](../ThreeBody/TimeExample.lean#L64) |

## 19. First lineups from moving starts

[Guide](MovingLineup.md) · [Definition of a first lineup](../ThreeBody/TravelLimit.lean#L22) · [The two alternatives](../ThreeBody/GlobalEscape.lean#L64)

| Claim | Lean proof |
|---|---|
| Negative energy and zero angular momentum guarantee a unique motion up to first alignment from noncollinear data | [Starting-data theorem](../ThreeBody/InitialLineup.lean#L28) · [Uniqueness](../ThreeBody/TravelContact.lean#L36) |
| A finite end has limiting positions even when the velocities diverge | [Motion bound](../ThreeBody/FlightAllowance.lean#L59) · [Position limit](../ThreeBody/TravelLimit.lean#L40) · [Extension argument](../ThreeBody/TravelContact.lean#L67) |
| At any energy, each finite first lineup gives a warning while the triangle is still noncollinear | [Equivalence](../ThreeBody/LineSignal.lean#L59) · [Time](../ThreeBody/SignalWindow.lean#L46) · [Positions](../ThreeBody/ImpactPositions.lean#L51) |
| Time and terminal positions vary continuously among zero-angular-momentum starts | [Finite time](../ThreeBody/ImpactTime.lean#L38) · [Position](../ThreeBody/ImpactContinuity.lean#L26) · [Infinite time](../ThreeBody/InfiniteTime.lean#L43) |
| All three sides can grow through a first lineup with positive energy | [Energy](../ThreeBody/GrowingExample.lean#L62) · [Initial area growth](../ThreeBody/GrowingLineup.lean#L59) · [Time bracket, middle body and strict growth](../ThreeBody/GrowingMotion.lean#L66) |

## 20. Which first lineups can a release reach?

See [the inverse problem at a collision](BinaryLineups.md). The target keeps all three labels and the actual distances.

| Statement | Lean |
|---|---|
| Continuous one-to-one maps of the plane into itself are open | [Circle test](../ThreeBody/CircleTest.lean#L34) · [Planar theorem](../ThreeBody/PlaneOpen.lean#L49) |
| The reachable set is an open topological disk with a continuous inverse | [Embedding](../ThreeBody/BrakeOpen.lean#L54) · [Disk](../ThreeBody/BrakeDisk.lean#L41) · [Nearby records](../ThreeBody/BrakeDisk.lean#L46) |
| Every pair stays separated a specified time before alignment | [Speed](../ThreeBody/RemainingSpeed.lean#L40) · [Minimum distance](../ThreeBody/RemainingGap.lean#L74) |
| An interval of positive binary distances requires a positive minimum starting area | [Torque](../ThreeBody/SignedTorque.lean#L51) · [Last instant](../ThreeBody/BinaryImpulse.lean#L27) · [Area](../ThreeBody/BinaryThickness.lean#L43) |
| Exactly one triangle per binary record at a given energy | [Small distances](../ThreeBody/BrakeOrigin.lean#L60) · [All distances](../ThreeBody/BinaryRay.lean#L50) · [Every pair](../ThreeBody/AllBinary.lean#L62) |

## 21. Ordinary lineups excluded at fixed energy

[Guide](MissingLineups.md) · [The reference energy and distances](../ThreeBody/HillGap.lean) · [A concrete counterexample](../ThreeBody/MissingLine.lean#L87)

| Question | Proof |
| --- | --- |
| How soon can a triangle released from rest flatten? | [Starting distances](../ThreeBody/MinimumTime.lean#L18) · [Energy alone](../ThreeBody/MinimumTime.lean#L34) |
| How much kinetic energy must it gain? | [Comparison path](../ThreeBody/TrialCurve.lean#L18) · [Uniform inequality](../ThreeBody/UniformGain.lean#L38) · [End of the fall](../ThreeBody/FlightSchedule.lean#L45) |
| Which limits can be excluded? | [Diameter estimate](../ThreeBody/HillClosure.lean#L59) · [Mass estimate](../ThreeBody/UniformExclusion.lean#L24) · [Every shape](../ThreeBody/UniformExclusion.lean#L43) |

## 22. Reconstructing one fall from a photograph

[Guide and example](Snapshots.md) · [Motions before alignment](../ThreeBody/NewtonDrop.lean#L49) · [At alignment](../ThreeBody/DatedLine.lean#L27)

| Question | Proof |
| --- | --- |
| Why does every eligible shape occur? | [One-to-one](../ThreeBody/SliceShape.lean#L68) · [Open](../ThreeBody/SliceOpen.lean#L77) · [Closed](../ThreeBody/SliceClosed.lean#L75) · [Onto](../ThreeBody/SliceCover.lean#L28) |
| How does a picture give the velocities? | [Fixed coordinates](../ThreeBody/InteriorVelocity.lean#L54) · [Last velocity](../ThreeBody/InteriorUnique.lean#L43) · [All positions and velocities](../ThreeBody/InteriorUnique.lean#L67) |
| Do nearby measurements give nearby release lengths and times? | [Forward](../ThreeBody/ReleaseSample.lean#L65) · [Inverse](../ThreeBody/SampleInverse.lean#L39) · [Domain](../ThreeBody/ReadSnapshot.lean#L28) |
| Can the time be supplied instead? | [Scaling](../ThreeBody/ChangeScale.lean#L22) · [Intermediate value](../ThreeBody/ScaleClock.lean#L28) · [Every positive time](../ThreeBody/DatedSnapshot.lean#L48) |
| Which times work at alignment? | [All sufficiently late times](../ThreeBody/DatedLine.lean#L67) · [Early exclusion](../ThreeBody/DatedLine.lean#L76) · [Every time exactly at collision targets](../ThreeBody/DatedCollision.lean#L63) |
| Can time and energy be interchanged continuously? | [Triangle](../ThreeBody/TimeEnergy.lean#L24) · [Collision](../ThreeBody/TimeEnergy.lean#L56) |
| What is proved in the 3–4–5 example? | [Known energy](../ThreeBody/SnapshotExample.lean#L66) · [Known time](../ThreeBody/SnapshotExample.lean#L79) |

## 23. The boundary of the first-lineup map

[Guide and example](LineupBoundary.md) · [Disk theorem](../ThreeBody/DiskBoundary.lean#L62) · [Calculation](../checks/research/verify_brake_map.py)

| Question | Proof |
| --- | --- |
| Does every flat start have a well-defined limiting time? | [Admissible starts](../ThreeBody/FlatSources.lean#L84) · [Clock](../ThreeBody/ClosedRelease.lean#L73) · [Convergence](../ThreeBody/ClosedRelease.lean#L60) |
| Is the physical motion regular up to this time? | [Collinear fall](../ThreeBody/FlatFall.lean#L41) · [Comparison form](../ThreeBody/EdgeSupport.lean#L45) |
| Can two limiting records coincide? | [Time and energy](../ThreeBody/SupportClock.lean#L20) · [Uniqueness](../ThreeBody/EdgeInverse.lean#L61) · [Continuous inverse](../ThreeBody/ClosedLineups.lean#L36) |
| Which records are on the boundary? | [Relative frontier](../ThreeBody/ClosedLineups.lean#L53) · [Three arcs](../ThreeBody/BoundaryArcs.lean#L56) · [Disjointness](../ThreeBody/BoundaryArcs.lean#L72) · [Middle label](../ThreeBody/BoundaryArcs.lean#L79) |
| Can a particular ratio of lengths occur? | [First missing size](../ThreeBody/LineRadius.lean#L47) · [Bounds](../ThreeBody/LineWindow.lean#L26) · [Every direction](../ThreeBody/LineWindow.lean#L54) |

## Complete axiom audit

These 1965 declarations are grouped by their role in the proofs. The [verification guide](Verification.md) also lists the source modules.

### Direct collapse

**Forces and area in the physical and reduced descriptions**

* [`Gaps.resolved_x`](../ThreeBody/ForceFrame.lean#L66)
* [`Gaps.resolved_y`](../ThreeBody/ForceFrame.lean#L73)
* [`Gaps.xy_rank`](../ThreeBody/ForceFrame.lean#L81)
* [`Masses.center_accel`](../ThreeBody/PhysicalForces.lean#L58)
* [`Masses.project_accel`](../ThreeBody/PhysicalForces.lean#L72)

**Restoring all three bodies and reversing time in both directions**

* [`Masses.project_place`](../ThreeBody/Positions.lean#L55)
* [`Masses.center_place`](../ThreeBody/Positions.lean#L58)
* [`Masses.restore`](../ThreeBody/Positions.lean#L63)
* [`Fall.flight`](../ThreeBody/Incoming.lean#L76)
* [`Flight.lift`](../ThreeBody/RestoreFall.lean#L46)
* [`physical_iff`](../ThreeBody/RestoreFall.lean#L77)

**Centered energy, inward dilation and right derivatives at the ordinary start**

* [`Masses.centered_formula`](../ThreeBody/PhysicalData.lean#L67)
* [`Masses.inward_eq`](../ThreeBody/PhysicalData.lean#L79)
* [`Masses.energy_eq`](../ThreeBody/PhysicalData.lean#L90)
* [`Fall.starting_velocity`](../ThreeBody/LaunchReadings.lean#L22)
* [`Fall.starting_dilation`](../ThreeBody/LaunchReadings.lean#L31)

**Physical launches at specified time, energy and dilation**

* [`Collapse.measure_unique`](../ThreeBody/LaunchReadings.lean#L52)
* [`Collapse.time_unique`](../ThreeBody/LaunchReadings.lean#L60)
* [`physical_time`](../ThreeBody/PhysicalLaunch.lean#L22)
* [`physical_energy`](../ThreeBody/PhysicalLaunch.lean#L51)
* [`physical_dilation`](../ThreeBody/PhysicalLaunch.lean#L58)
* [`physical_negative`](../ThreeBody/PhysicalLaunch.lean#L66)
* [`physical_graph`](../ThreeBody/PhysicalLaunch.lean#L89)

**Energy, behavior at collision and vanishing angular momentum**

* [`Flight.hr`](../ThreeBody/Flight.lean#L63)
* [`Flight.spent_start`](../ThreeBody/FlightInitial.lean#L41)
* [`Flight.still`](../ThreeBody/FlightInitial.lean#L120)

**Velocity comparison at common time and strict estimates under rescaling**

* [`Flight.balance_deriv`](../ThreeBody/FlightCompare.lean#L25)
* [`Flight.velocity_unique`](../ThreeBody/FlightCompare.lean#L99)
* [`Flight.strict_support`](../ThreeBody/Supports.lean#L69)
* [`Flight.radial_growth`](../ThreeBody/Supports.lean#L81)

**Out-and-back test path and uniqueness for specified measurements**

* [`Flight.folded`](../ThreeBody/Fold.lean#L75)
* [`Flight.duration_bound`](../ThreeBody/DirectPair.lean#L36)
* [`Flight.energy_unique`](../ThreeBody/DirectPair.lean#L97)
* [`Flight.dilation_unique`](../ThreeBody/DirectPair.lean#L88)
* [`Flight.pair_unique`](../ThreeBody/DirectPair.lean#L80)

**Smoothed minimizers, rank and control at the regular endpoint**

* [`Variational.Fixed.exists_best`](../ThreeBody/FixedMinimum.lean#L87)
* [`Variational.Fixed.Best.solve`](../ThreeBody/FixedVariation.lean#L112)
* [`Variational.Fixed.Fit.full`](../ThreeBody/FixedMirror.lean#L83)
* [`Variational.Fixed.Fit.kinetic_cap`](../ThreeBody/FixedBounds.lean#L91)
* [`Variational.regular_finish`](../ThreeBody/RegularFinish.lean#L68)

**Limit, existence at each time and unique launch velocity**

* [`Flight.select`](../ThreeBody/FlightExists.lean#L39)
* [`Flight.exists_unit`](../ThreeBody/FlightExists.lean#L66)
* [`Flight.exists_at`](../ThreeBody/FlightExists.lean#L79)
* [`direct_time`](../ThreeBody/FlightExists.lean#L96)

**Dependence on the prescribed triangle and duration**

* [`Flight.trace_limit`](../ThreeBody/EndpointSpeeds.lean#L88)
* [`Flight.launch_limit`](../ThreeBody/LaunchLimit.lean#L87)
* [`launch_graph`](../ThreeBody/FlightGraph.lean#L25)
* [`Schedule.observed`](../ThreeBody/FlightGraph.lean#L65)

**Bounds for short and long journeys**

* [`Flight.speed_bound`](../ThreeBody/LongSpeed.lean#L73)
* [`Flight.duration_estimates`](../ThreeBody/DurationEstimates.lean#L26)
* [`Schedule.small_negative`](../ThreeBody/DurationEstimates.lean#L114)

**Identification by velocities, energy and dilation**

* [`DirectLaunch.time_injective`](../ThreeBody/InverseLaunch.lean#L36)
* [`DirectLaunch.measure_unique`](../ThreeBody/InverseLaunch.lean#L46)
* [`direct_energy`](../ThreeBody/InverseLaunch.lean#L61)
* [`direct_dilation`](../ThreeBody/InverseLaunch.lean#L85)
* [`negative_interval`](../ThreeBody/InverseLaunch.lean#L111)

### First alignment

**Physical forces, energy and changes of mass and time units**

* [`Uniform.project_accel`](../ThreeBody/EqualFrame.lean#L61)
* [`Uniform.energy`](../ThreeBody/EqualFrame.lean#L69)
* [`Uniform.Units.accel`](../ThreeBody/EqualUnits.lean#L41)
* [`Uniform.Units.energy`](../ThreeBody/EqualUnits.lean#L66)
* [`Uniform.Eject.normalize`](../ThreeBody/Eject.lean#L77)
* [`Uniform.Eject.denormalize`](../ThreeBody/Eject.lean#L84)

**Collinearity, distance ratios and the equilateral shape**

* [`Uniform.line_iff`](../ThreeBody/Eject.lean#L34)
* [`Uniform.shape_iff`](../ThreeBody/MeasuredShape.lean#L49)
* [`Uniform.pole_iff`](../ThreeBody/MeasuredShape.lean#L62)
* [`Uniform.view_project`](../ThreeBody/MeasuredShape.lean#L112)

**Conversion between physical paths and normalized histories in both directions**

* [`Uniform.Eject.motion`](../ThreeBody/ProjectEjection.lean#L49)
* [`Uniform.Eject.hit`](../ThreeBody/ProjectEjection.lean#L70)
* [`Uniform.rebuild`](../ThreeBody/RestoreEjection.lean#L40)
* [`Uniform.observed_iff`](../ThreeBody/RestoreEjection.lean#L73)
* [`Uniform.Eject.uniform_center`](../ThreeBody/MovingCenter.lean#L37)
* [`Uniform.Eject.first`](../ThreeBody/PhysicalFirst.lean#L51)

**Planar and spatial statements with the physical equations**

* [`Uniform.planar`](../ThreeBody/PhysicalAlignment.lean#L44)
* [`Uniform.spatial`](../ThreeBody/PhysicalAlignment.lean#L47)
* [`Uniform.planar_disk`](../ThreeBody/PhysicalAlignment.lean#L66)
* [`Uniform.spatial_disk`](../ThreeBody/PhysicalAlignment.lean#L70)

**Every labeled lineup, intersections and the three binary cases**

* [`Uniform.on_rim`](../ThreeBody/PhysicalLineup.lean#L33)
* [`Uniform.Eject.positive`](../ThreeBody/PhysicalLineup.lean#L44)
* [`Uniform.planar_line`](../ThreeBody/PhysicalLineup.lean#L73)
* [`Uniform.spatial_line`](../ThreeBody/PhysicalLineup.lean#L77)
* [`Uniform.Alignment.cross`](../ThreeBody/PhysicalLineup.lean#L83)
* [`Uniform.same_pairs`](../ThreeBody/BinaryLineup.lean#L41)
* [`Uniform.planar_binary`](../ThreeBody/BinaryLineup.lean#L55)
* [`Uniform.spatial_binary`](../ThreeBody/BinaryLineup.lean#L58)

**Inertia, clocks and the limiting equilateral shape**

* [`Motion.virial`](../ThreeBody/Endpoints.lean#L121)
* [`Motion.common_clock`](../ThreeBody/Rigidity.lean#L51)
* [`Motion.history`](../ThreeBody/Similarity.lean#L127)
* [`Motion.pole_limit`](../ThreeBody/Pole.lean#L44)

**The first time the triangle reaches a line**

* [`Motion.duration_bound`](../ThreeBody/Horizon.lean#L100)
* [`Motion.prolong`](../ThreeBody/Continuation.lean#L49)
* [`Prefix.close`](../ThreeBody/FiniteEnd.lean#L121)
* [`Motion.first_hit`](../ThreeBody/First.lean#L104)
* [`Motion.shape_limit`](../ThreeBody/Arc.lean#L46)

**Absence of crossings and agreement at a shared endpoint**

* [`FirstHit.simple`](../ThreeBody/Shapes.lean#L78)
* [`FirstHit.latitude`](../ThreeBody/Arc.lean#L76)
* [`FirstHit.noncrossing`](../ThreeBody/Crossing.lean#L113)
* [`FirstHit.meet_inside`](../ThreeBody/Arc.lean#L96)
* [`FirstHit.meet_end`](../ThreeBody/Arc.lean#L110)

**Existence for the smoothed variational problem**

* [`Variational.exists_best`](../ThreeBody/Direct.lean#L71)
* [`Variational.Best.solve`](../ThreeBody/Variation.lean#L82)
* [`Variational.soft_arc`](../ThreeBody/SoftArc.lean#L107)

**Separation and Newton’s equations in the limit**

* [`Fan.sample`](../ThreeBody/Fan.lean#L118)
* [`Fan.spread`](../ThreeBody/Spread.lean#L104)
* [`Variational.separation`](../ThreeBody/Impact.lean#L64)
* [`Variational.newton_limit`](../ThreeBody/NewtonLimit.lean#L79)

**Positive duration and existence at prescribed boundary shapes**

* [`Variational.positive_duration`](../ThreeBody/CurveLimit.lean#L97)
* [`Variational.cluster`](../ThreeBody/ArcLimit.lean#L70)
* [`Variational.exact_open`](../ThreeBody/ArcLimit.lean#L104)
* [`Variational.no_flat_limit`](../ThreeBody/Boundary.lean#L51)
* [`Variational.BasisPair.hit`](../ThreeBody/Boundary.lean#L108)

**Coverage, uniqueness and continuity of normalized histories**

* [`Shapes.reach_rim`](../ThreeBody/Disk.lean#L75)
* [`Shapes.reach_interior`](../ThreeBody/Disk.lean#L83)
* [`Shapes.History.no_crossing`](../ThreeBody/History.lean#L86)
* [`Shapes.unique_alignment`](../ThreeBody/History.lean#L101)
* [`Shapes.unique_interior`](../ThreeBody/History.lean#L107)
* [`Shapes.curve_cont`](../ThreeBody/Conjecture50.lean#L17)

**The five properties in general, planar and spatial form**

* [`Shapes.conjecture50`](../ThreeBody/Conjecture50.lean#L79)
* [`Shapes.planar`](../ThreeBody/Conjecture50.lean#L93)
* [`Shapes.spatial`](../ThreeBody/Conjecture50.lean#L96)

**Joint continuity and the homeomorphism of the disk**

* [`Shapes.moving_view`](../ThreeBody/MovingTime.lean#L92)
* [`Shapes.continuous_family`](../ThreeBody/EndpointAngles.lean#L119)
* [`Shapes.radial_surj`](../ThreeBody/PolarDisk.lean#L72)
* [`Shapes.disk_homeomorphism`](../ThreeBody/DiskHomeo.lean#L79)
* [`Shapes.foliation`](../ThreeBody/DiskHomeo.lean#L141)
* [`Shapes.planar_foliation`](../ThreeBody/DiskHomeo.lean#L163)
* [`Shapes.spatial_foliation`](../ThreeBody/DiskHomeo.lean#L167)

### Euler action

**Lower bound, the path that attains it and the converse**

* [`Euler.lower_bound`](../ThreeBody/Action.lean#L160)
* [`Euler.axis_attains`](../ThreeBody/Orbit.lean#L102)
* [`Euler.minimizes`](../ThreeBody/Orbit.lean#L117)
* [`Euler.destabilize`](../ThreeBody/Necessity.lean#L82)
* [`Euler.minimizes_iff`](../ThreeBody/Necessity.lean#L94)
* [`Euler.parabolic_iff`](../ThreeBody/Necessity.lean#L104)
* [`Euler.symmetric_iff`](../ThreeBody/Necessity.lean#L109)

**Translation to the two relative gaps**

* [`Gaps.least_iff`](../ThreeBody/Physical.lean#L82)
* [`Gaps.criterion`](../ThreeBody/Physical.lean#L108)
* [`Gaps.parabolic_criterion`](../ThreeBody/Physical.lean#L115)

**Mass metric, potential, balance and the Newton equations**

* [`Masses.potential`](../ThreeBody/Masses.lean#L84)
* [`Masses.inertia`](../ThreeBody/Masses.lean#L94)
* [`Masses.every_mass`](../ThreeBody/Masses.lean#L107)
* [`Masses.newton`](../ThreeBody/Newton.lean#L118)

**Nonnegative energies and the exact equal-outer-mass threshold**

* [`Clock.ray`](../ThreeBody/Clock.lean#L131)
* [`Clock.reaches`](../ThreeBody/Clock.lean#L145)
* [`Gaps.all_energies`](../ThreeBody/Clock.lean#L153)
* [`Outer.represents`](../ThreeBody/Symmetric.lean#L38)
* [`Outer.sharp`](../ThreeBody/Symmetric.lean#L82)

### Seven close passes

**Uniform and nominal arithmetic for a table of polynomial enclosures**

* [`Seven.tail_bound`](../ThreeBody/SevenArithmetic.lean#L28)
* [`Seven.eval_half`](../ThreeBody/SevenArithmetic.lean#L38)
* [`Seven.Output.envelope`](../ThreeBody/SevenArithmetic.lean#L96)
* [`Seven.Output.nominal`](../ThreeBody/SevenArithmetic.lean#L106)
* [`Seven.Output.nominal_agreement`](../ThreeBody/SevenChecks.lean#L64)

**Integer table, reporting precision, order and consistency with both runs**

* [`Seven.digits`](../ThreeBody/SevenDigits.lean#L26)
* [`Seven.tasks`](../ThreeBody/SevenDigits.lean#L36)
* [`Seven.widths`](../ThreeBody/SevenTable.lean#L22)
* [`Seven.windows`](../ThreeBody/SevenTable.lean#L28)
* [`Seven.table`](../ThreeBody/SevenTable.lean#L39)
* [`Seven.nominal`](../ThreeBody/SevenTable.lean#L56)
* [`Seven.compatible`](../ThreeBody/SevenTable.lean#L63)

**Minimum in a bracket, change of clock, exclusions and residual bounds**

* [`Seven.Bracket.one_minimum`](../ThreeBody/SevenMinimum.lean#L87)
* [`Seven.Bracket.residual`](../ThreeBody/SevenMinimum.lean#L93)
* [`Seven.Clock.local_min`](../ThreeBody/SevenClock.lean#L30)
* [`Seven.descending_excludes`](../ThreeBody/SevenClock.lean#L72)
* [`Seven.Approx.contains`](../ThreeBody/SevenClock.lean#L98)

**Conditional completeness and count from an interval cover**

* [`Seven.Cover.exhaustive`](../ThreeBody/SevenCount.lean#L73)
* [`Seven.Cover.seven`](../ThreeBody/SevenCount.lean#L100)

### Starting velocities

**Comparison across ordinary intervals, angular momentum and the collision obstruction**

* [`Sundman.Pieces.compare`](../ThreeBody/RegularPieces.lean#L24)
* [`Sundman.Approach.quadratic`](../ThreeBody/CollapseBarrier.lean#L42)
* [`Sundman.Approach.obstruction`](../ThreeBody/CollapseBarrier.lean#L82)
* [`Dynamics.angular`](../ThreeBody/Momentum.lean#L38)
* [`Sundman.spin_bound`](../ThreeBody/Momentum.lean#L60)

**Initial derivative, conserved quantities, necessary conditions and classes of motion**

* [`Sundman.Total.starting_velocity`](../ThreeBody/TotalApproach.lean#L65)
* [`Sundman.Total.conservation`](../ThreeBody/TotalApproach.lean#L98)
* [`Sundman.Total.momentum`](../ThreeBody/TotalApproach.lean#L114)
* [`Sundman.Total.zero_angular`](../ThreeBody/Sundman.lean#L61)
* [`Sundman.Total.deadline`](../ThreeBody/Sundman.lean#L72)
* [`Sundman.Total.inward_start`](../ThreeBody/Sundman.lean#L80)
* [`Sundman.exclude_spin`](../ThreeBody/Sundman.lean#L94)
* [`Sundman.exclude_outward`](../ThreeBody/Sundman.lean#L99)
* [`Sundman.classical`](../ThreeBody/ClassicalFall.lean#L46)
* [`Sundman.of_direct`](../ThreeBody/ClassicalFall.lean#L87)

**Minimum of the shape potential and the inward speed required for collision**

* [`Sundman.minimum`](../ThreeBody/ShapeMinimum.lean#L77)
* [`Sundman.at_equilateral`](../ThreeBody/ShapeMinimum.lean#L87)
* [`Sundman.Approach.comparison`](../ThreeBody/RadialBound.lean#L27)
* [`Sundman.Total.radial_bound`](../ThreeBody/RadialBound.lean#L81)
* [`Sundman.exclude_slow`](../ThreeBody/RadialBound.lean#L94)
* [`Sundman.EventuallyCollides.test`](../ThreeBody/Equilateral.lean#L27)

**Complete test for equilateral starts at nonnegative energy**

* [`Sundman.equality_case`](../ThreeBody/PureContraction.lean#L46)
* [`Sundman.direct_of_contracts`](../ThreeBody/Equilateral.lean#L66)
* [`Sundman.equilateral_iff`](../ThreeBody/Equilateral.lean#L76)
* [`Sundman.equilateral_test`](../ThreeBody/Equilateral.lean#L84)
* [`Sundman.equilateral_energy`](../ThreeBody/Equilateral.lean#L94)

**Earliest and latest possible times, with equality at zero energy for equilateral starts**

* [`Sundman.Total.earliest`](../ThreeBody/CollapseClock.lean#L80)
* [`Sundman.Total.latest`](../ThreeBody/CollapseClock.lean#L67)
* [`Sundman.Total.parabolic_clock`](../ThreeBody/ParabolicClock.lean#L48)

### Worked examples

**Angular momentum for a common velocity multiplier and for independent changes to 22 inputs**

* [`Seven.spin_value`](../ThreeBody/SevenVelocity.lean#L28)
* [`Seven.exclude`](../ThreeBody/SevenVelocity.lean#L37)
* [`Seven.Neighborhood.margin`](../ThreeBody/SevenNeighborhood.lean#L71)
* [`Seven.Neighborhood.exclude`](../ThreeBody/SevenNeighborhood.lean#L104)

**A scalene triangle and the effect of rounding starting velocities**

* [`Scalene.direct`](../ThreeBody/Scalene.lean#L27)
* [`Scalene.spins`](../ThreeBody/Scalene.lean#L44)
* [`Scalene.rounded`](../ThreeBody/Scalene.lean#L49)

**Exact collision in a unit triangle and a family of nearby launches that cannot collide as a triple**

* [`UnitTriangle.placement`](../ThreeBody/UnitTriangle.lean#L37)
* [`UnitTriangle.energy`](../ThreeBody/UnitTriangle.lean#L49)
* [`UnitTriangle.inward`](../ThreeBody/UnitTriangle.lean#L57)
* [`UnitTriangle.spin`](../ThreeBody/UnitTriangle.lean#L62)
* [`UnitTriangle.perturbed`](../ThreeBody/UnitTriangle.lean#L72)
* [`UnitTriangle.time`](../ThreeBody/UnitTriangle.lean#L82)
* [`UnitTriangle.exact_launch`](../ThreeBody/UnitTriangle.lean#L97)

### Work and precision

**Coefficient products, error propagation, rounding and polynomial evaluation**

* [`Seven.Plan.products_eq`](../ThreeBody/SevenPlan.lean#L55)
* [`Seven.Plan.forty`](../ThreeBody/SevenPlan.lean#L66)
* [`Seven.Plan.growth`](../ThreeBody/SevenPlan.lean#L72)
* [`Seven.Plan.weighted`](../ThreeBody/SevenAccuracy.lean#L16)
* [`Seven.Plan.propagated`](../ThreeBody/SevenAccuracy.lean#L27)
* [`Seven.Plan.rounding`](../ThreeBody/SevenAccuracy.lean#L35)
* [`Seven.Plan.evaluation`](../ThreeBody/SevenAccuracy.lean#L61)
* [`Seven.Plan.readout`](../ThreeBody/SevenAccuracy.lean#L73)

**Probe limits and accuracy of the midpoint search under interval hypotheses**

* [`Seven.Plan.narrow_bound`](../ThreeBody/SevenBisect.lean#L37)
* [`Seven.Plan.Cell.refine`](../ThreeBody/SevenRefine.lean#L39)
* [`Seven.Plan.Reading.accuracy`](../ThreeBody/SevenRefine.lean#L54)
* [`Seven.Plan.Cell.result`](../ThreeBody/SevenRefine.lean#L66)
* [`Seven.Plan.probe_count`](../ThreeBody/SevenRefine.lean#L82)

**Endpoint tests, completeness and conditional count**

* [`Seven.Plan.interior_minimum`](../ThreeBody/SevenGrid.lean#L41)
* [`Seven.Plan.Crossing.event`](../ThreeBody/SevenGrid.lean#L79)
* [`Seven.Plan.Scan.accepted`](../ThreeBody/SevenScan.lean#L50)
* [`Seven.Plan.Scan.accepted_count`](../ThreeBody/SevenScan.lean#L62)
* [`Seven.Plan.Scan.work`](../ThreeBody/SevenScan.lean#L71)
* [`Seven.Plan.Scan.complete`](../ThreeBody/SevenScan.lean#L81)
* [`Seven.Plan.Scan.seven`](../ThreeBody/SevenScan.lean#L119)

**Integer midpoint, output widths, order and the 40-bit result**

* [`Seven.Plan.endpoint_error`](../ThreeBody/SevenOutput.lean#L18)
* [`Seven.Plan.exact_width`](../ThreeBody/SevenOutput.lean#L35)
* [`Seven.Plan.Scan.separated`](../ThreeBody/SevenOutput.lean#L49)
* [`Seven.Plan.Scan.forty_bits`](../ThreeBody/SevenOutput.lean#L64)

### Measurement and reconstruction

**How one or two right derivatives identify a direct launch**

* [`Trace.first`](../ThreeBody/MomentTrace.lean#L25)
* [`Trace.second`](../ThreeBody/MomentTrace.lean#L31)
* [`Trace.direct_unique`](../ThreeBody/MomentTrace.lean#L74)
* [`Trace.slope_iff`](../ThreeBody/TraceLaunch.lean#L26)
* [`Trace.curvature_iff`](../ThreeBody/TraceLaunch.lean#L37)
* [`Trace.by_slope`](../ThreeBody/TraceLaunch.lean#L51)
* [`Trace.by_curvature`](../ThreeBody/TraceLaunch.lean#L56)
* [`Trace.below_threshold`](../ThreeBody/TraceLaunch.lean#L64)

**Selection count, inverse inequality and one step of correction**

* [`Recovery.Certificate.contracts`](../ThreeBody/ReadingInverse.lean#L43)
* [`Recovery.Certificate.inverse`](../ThreeBody/ReadingInverse.lean#L49)
* [`Recovery.Certificate.unique`](../ThreeBody/ReadingInverse.lean#L66)
* [`Recovery.Certificate.correction`](../ThreeBody/ReadingInverse.lean#L73)
* [`Recovery.selections`](../ThreeBody/ReadingErrors.lean#L17)

**Two missing readings, an unknown bad reading and ambiguity with two errors**

* [`Recovery.AllSelections.stable`](../ThreeBody/ReadingErrors.lean#L42)
* [`Recovery.AllSelections.two_missing`](../ThreeBody/ReadingErrors.lean#L61)
* [`Recovery.AllSelections.one_bad`](../ThreeBody/ReadingErrors.lean#L67)
* [`Recovery.AllSelections.exact_one_bad`](../ThreeBody/ReadingErrors.lean#L75)
* [`Recovery.small_box`](../ThreeBody/ReadingErrors.lean#L83)
* [`Recovery.ambiguous`](../ThreeBody/ReadingErrors.lean#L94)

### Twenty-two independent input changes

**Consequences of the reported coefficients and real error bounds, including the gap between consecutive times**

* [`Seven.Cube.of_coefficients`](../ThreeBody/SevenCube.lean#L99)
* [`Seven.Cube.entries`](../ThreeBody/SevenCube.lean#L123)
* [`Seven.Cube.separation`](../ThreeBody/SevenCube.lean#L128)
* [`Seven.Cube.table`](../ThreeBody/SevenCube.lean#L139)

### The maximum and number of crossings

* [`Lobe.of_curvature`](../ThreeBody/Peak.lean#L31)
* [`Lobe.Peak.count`](../ThreeBody/Peak.lean#L104)
* [`Lobe.Peak.bracket`](../ThreeBody/Peak.lean#L117)
* [`Lobe.Bounds.drop`](../ThreeBody/HeightWindow.lean#L88)
* [`Lobe.Bounds.decreases`](../ThreeBody/HeightWindow.lean#L96)
* [`Lobe.Bounds.cont`](../ThreeBody/HeightWindow.lean#L100)
* [`Lobe.Bounds.crossing`](../ThreeBody/HeightWindow.lean#L117)
* [`Lobe.Bounds.counts`](../ThreeBody/LobeCount.lean#L47)
* [`Lobe.Bounds.critical`](../ThreeBody/LobeCount.lean#L67)
* [`Lobe.Bounds.earlier`](../ThreeBody/LobeCount.lean#L78)

### The direct velocity and the remaining launch correspondence

* [`Lobe.one_direct`](../ThreeBody/LaunchCount.lean#L44)
* [`Lobe.Correspondence.add_one`](../ThreeBody/LaunchCount.lean#L56)
* [`Lobe.Correspondence.diagram`](../ThreeBody/LaunchCount.lean#L85)
* [`Lobe.Correspondence.above`](../ThreeBody/LaunchCount.lean#L98)

### From numerical readings to a rigorous error bound

* [`Lobe.Bounds.turn_error`](../ThreeBody/TurnError.lean#L22)
* [`Lobe.Bounds.three_readings`](../ThreeBody/TurnError.lean#L67)
* [`Lobe.Clock.width`](../ThreeBody/TurnError.lean#L98)
* [`Lobe.Bounds.parabola`](../ThreeBody/TangentBounds.lean#L73)
* [`Lobe.Bounds.height_from_slope`](../ThreeBody/TangentBounds.lean#L87)
* [`Lobe.LogRadius.fast`](../ThreeBody/LogRadius.lean#L33)
* [`Lobe.LogRadius.step`](../ThreeBody/LogRadius.lean#L54)
* [`Lobe.Shots.slope`](../ThreeBody/ThreeReadings.lean#L43)
* [`Lobe.Shots.residual`](../ThreeBody/ThreeReadings.lean#L60)

### The transition energy and the physical example

* [`Lobe.endpoints`](../ThreeBody/CriticalInterval.lean#L23)
* [`Lobe.narrower`](../ThreeBody/CriticalInterval.lean#L27)
* [`Lobe.signs`](../ThreeBody/CriticalInterval.lean#L44)
* [`Lobe.encloses`](../ThreeBody/CriticalInterval.lean#L65)
* [`Lobe.bracketed_count`](../ThreeBody/CriticalInterval.lean#L82)
* [`Lobe.physical_radius`](../ThreeBody/LowTriangle.lean#L27)
* [`Lobe.example_direct`](../ThreeBody/LowTriangle.lean#L59)
* [`Lobe.height_transition`](../ThreeBody/LowTriangle.lean#L66)
* [`Lobe.example_count`](../ThreeBody/LowTriangle.lean#L78)
* [`Lobe.concrete_counts`](../ThreeBody/LowTriangle.lean#L89)

### Crossing records with arbitrary repetitions

* [`Crossings.Erases.parity`](../ThreeBody/Cancellation.lean#L79)
* [`Crossings.normal_reached`](../ThreeBody/Cancellation.lean#L138)
* [`Crossings.normal_unique`](../ThreeBody/Cancellation.lean#L163)
* [`Crossings.letter`](../ThreeBody/PassageWords.lean#L31)
* [`Crossings.empty_block`](../ThreeBody/PassageWords.lean#L24)
* [`Crossings.middle`](../ThreeBody/PassageWords.lean#L37)
* [`Crossings.Passage.exact_record`](../ThreeBody/PassageWords.lean#L71)
* [`Crossings.Passage.same_hemisphere`](../ThreeBody/PassageWords.lean#L75)
* [`Crossings.Passage.across`](../ThreeBody/PassageWords.lean#L67)
* [`Crossings.repeat_record`](../ThreeBody/PassageWords.lean#L83)

### Matching the local passages on finite or infinite lists

* [`Matching.Uniform.solve`](../ThreeBody/Simultaneous.lean#L72)
* [`Matching.Uniform.error`](../ThreeBody/Simultaneous.lean#L88)
* [`Matching.fixed_iff`](../ThreeBody/BlockMatching.lean#L36)
* [`Matching.close`](../ThreeBody/BlockMatching.lean#L71)
* [`Matching.approach`](../ThreeBody/BlockMatching.lean#L76)
* [`Matching.locality`](../ThreeBody/BlockMatching.lean#L83)
* [`Matching.LocalRule.small`](../ThreeBody/PassageBalls.lean#L50)
* [`Matching.LocalRule.simultaneous`](../ThreeBody/PassageBalls.lean#L58)
* [`Matching.periodic`](../ThreeBody/JoinedPassages.lean#L43)
* [`Matching.glue`](../ThreeBody/JoinedPassages.lean#L27)
* [`Matching.realize`](../ThreeBody/JoinedPassages.lean#L62)

### All possible energies for direct collapse

* [`Window.enclose`](../ThreeBody/TimeWindow.lean#L25)
* [`Flight.negative_window`](../ThreeBody/TimeWindow.lean#L59)
* [`Placement.at_time`](../ThreeBody/DirectEnergy.lean#L52)
* [`Placement.joint`](../ThreeBody/DirectEnergy.lean#L63)
* [`Placement.slow`](../ThreeBody/DirectEnergy.lean#L93)
* [`Placement.window`](../ThreeBody/EnergyFloor.lean#L22)
* [`Placement.minimum_exists`](../ThreeBody/EnergyFloor.lean#L38)
* [`Placement.minimizes`](../ThreeBody/EnergyFloor.lean#L60)
* [`Placement.leastEnergy_cont`](../ThreeBody/EnergyFloor.lean#L69)
* [`Placement.straddle`](../ThreeBody/DirectRange.lean#L21)
* [`Placement.realize`](../ThreeBody/DirectRange.lean#L37)
* [`Placement.two_launches`](../ThreeBody/DirectRange.lean#L50)
* [`Placement.range_iff`](../ThreeBody/DirectRange.lean#L59)
* [`Placement.lower_bound`](../ThreeBody/DirectRange.lean#L75)
* [`Flight.early_order`](../ThreeBody/ShortBranch.lean#L33)
* [`Collapse.early_order`](../ThreeBody/ShortBranch.lean#L47)
* [`Trace.leastCurvature_cont`](../ThreeBody/CurvatureRange.lean#L17)
* [`Trace.curvature_range`](../ThreeBody/CurvatureRange.lean#L20)
* [`Trace.ambiguous`](../ThreeBody/CurvatureRange.lean#L27)

### Counting the surviving phases in 36 observations

* [`Probes.schedule`](../ThreeBody/ClockResidues.lean#L39)
* [`Probes.bits`](../ThreeBody/ClockResidues.lean#L42)
* [`Probes.row`](../ThreeBody/ClockResidues.lean#L58)
* [`Probes.decode`](../ThreeBody/ClockResidues.lean#L73)
* [`Probes.read_eq`](../ThreeBody/ClockResidues.lean#L81)
* [`Probes.nine`](../ThreeBody/ClockCount.lean#L11)
* [`Probes.solutions`](../ThreeBody/ClockCount.lean#L21)
* [`Probes.satisfying_count`](../ThreeBody/ClockCount.lean#L33)
* [`Probes.survives`](../ThreeBody/ClockCount.lean#L35)
* [`Probes.all_centers`](../ThreeBody/ClockCount.lean#L47)
* [`Probes.exact_phase`](../ThreeBody/ClockPhase.lean#L26)
* [`Probes.slip_bound`](../ThreeBody/ClockPhase.lean#L34)
* [`Probes.near`](../ThreeBody/ClockPhase.lean#L51)
* [`Probes.far`](../ThreeBody/ClockPhase.lean#L63)
* [`Probes.size`](../ThreeBody/ProbeSeparation.lean#L16)
* [`Probes.motion`](../ThreeBody/ProbeSeparation.lean#L32)
* [`Probes.hit`](../ThreeBody/ProbeSeparation.lean#L50)
* [`Probes.miss`](../ThreeBody/ProbeSeparation.lean#L63)
* [`Probes.classify`](../ThreeBody/ProbeSeparation.lean#L79)
* [`Probes.chord_bounds`](../ThreeBody/ProbeGeometry.lean#L24)
* [`Probes.chord_sq`](../ThreeBody/ProbeGeometry.lean#L36)
* [`Probes.inner_test`](../ThreeBody/ProbeGeometry.lean#L47)
* [`Probes.outer_test`](../ThreeBody/ProbeGeometry.lean#L56)
* [`Probes.later_hit`](../ThreeBody/ProbeGeometry.lean#L80)
* [`Probes.later_miss`](../ThreeBody/ProbeGeometry.lean#L90)
* [`Probes.Reliable.sandwich`](../ThreeBody/ProbeEvents.lean#L56)
* [`Probes.readings`](../ThreeBody/ProbeEvents.lean#L80)
* [`Probes.length`](../ThreeBody/ProbeEvents.lean#L93)
* [`Probes.Reliable.enclosure`](../ThreeBody/ProbeProbability.lean#L23)
* [`Probes.decimal`](../ThreeBody/ProbeProbability.lean#L33)
* [`Probes.dyadic`](../ThreeBody/ProbeProbability.lean#L38)
* [`Probes.decode80`](../ThreeBody/ProbeProbability.lean#L43)
* [`Probes.decode56`](../ThreeBody/ProbeProbability.lean#L68)
* [`Probes.fails55`](../ThreeBody/ProbeProbability.lean#L76)
* [`Probes.precision`](../ThreeBody/ProbeProbability.lean#L89)

### Comparison with the radial motion and the early launch

* [`Sundman.Pieces.reverse_compare`](../ThreeBody/ReturnParameter.lean#L22)
* [`Sundman.Arc.elapsed_strict`](../ThreeBody/KeplerArc.lean#L67)
* [`Sundman.Arc.radius_deriv`](../ThreeBody/KeplerArc.lean#L87)
* [`Sundman.Arc.velocity_deriv`](../ThreeBody/KeplerArc.lean#L95)
* [`Sundman.Arc.energy`](../ThreeBody/KeplerArc.lean#L106)
* [`Sundman.Arc.small_time`](../ThreeBody/KeplerArc.lean#L120)
* [`Sundman.Arc.radial_tangent`](../ThreeBody/KeplerCompare.lean#L51)
* [`Sundman.Arc.J_deriv`](../ThreeBody/KeplerCompare.lean#L79)
* [`Sundman.Arc.J_mono`](../ThreeBody/KeplerCompare.lean#L95)
* [`Sundman.Approach.near_end`](../ThreeBody/KeplerEndpoint.lean#L20)
* [`Sundman.Arc.J_lower`](../ThreeBody/KeplerEndpoint.lean#L40)
* [`Sundman.Arc.J_nonneg`](../ThreeBody/KeplerEndpoint.lean#L55)
* [`Sundman.Arc.excess_deriv`](../ThreeBody/KeplerEndpoint.lean#L72)
* [`Sundman.Arc.excess_mono`](../ThreeBody/KeplerEndpoint.lean#L85)
* [`Sundman.Arc.compare`](../ThreeBody/KeplerEndpoint.lean#L102)
* [`Sundman.Arc.ref_energy`](../ThreeBody/KeplerTimes.lean#L25)
* [`Sundman.Arc.ref_k`](../ThreeBody/KeplerTimes.lean#L29)
* [`Sundman.Arc.ref_peak`](../ThreeBody/KeplerTimes.lean#L33)
* [`Sundman.Arc.other_time`](../ThreeBody/KeplerTimes.lean#L47)
* [`Sundman.Total.at_angle`](../ThreeBody/KeplerTimes.lean#L72)
* [`Sundman.Total.excluded_interval`](../ThreeBody/KeplerTimes.lean#L95)
* [`Collapse.at_angle`](../ThreeBody/KeplerTimes.lean#L115)
* [`Collapse.excluded_interval`](../ThreeBody/KeplerTimes.lean#L122)
* [`Sundman.Arc.cutoff_eq`](../ThreeBody/ShortAngle.lean#L50)
* [`Sundman.Arc.cutoff_unique`](../ThreeBody/ShortAngle.lean#L56)
* [`Sundman.Arc.ratio_range`](../ThreeBody/ShortAngle.lean#L64)
* [`Sundman.Arc.cutoff_time`](../ThreeBody/ShortAngle.lean#L73)
* [`Sundman.Arc.short_radial`](../ThreeBody/EarlyCollapse.lean#L23)
* [`Sundman.Arc.cutoff_scale`](../ThreeBody/EarlyCollapse.lean#L34)
* [`Sundman.Total.early_speed`](../ThreeBody/EarlyCollapse.lean#L47)
* [`Collapse.early_speed`](../ThreeBody/EarlyCollapse.lean#L66)
* [`Collapse.only_early`](../ThreeBody/EarlyCollapse.lean#L72)
* [`Placement.below_at_peak`](../ThreeBody/NegativeLaunch.lean#L20)
* [`Placement.separated`](../ThreeBody/NegativeLaunch.lean#L32)
* [`Placement.two_by_size`](../ThreeBody/NegativeLaunch.lean#L55)
* [`Placement.upper_bound`](../ThreeBody/NegativeLaunch.lean#L69)
* [`negative_split`](../ThreeBody/NegativeLaunch.lean#L83)

### Changing the clock and the late launch

* [`Dilation.dclock`](../ThreeBody/ActionClock.lean#L44)
* [`Dilation.dbase`](../ThreeBody/ActionClock.lean#L52)
* [`Dilation.darea`](../ThreeBody/ActionClock.lean#L58)
* [`Dilation.clock_end`](../ThreeBody/ActionClock.lean#L77)
* [`Dilation.Valid.strict`](../ThreeBody/ActionClock.lean#L105)
* [`Dilation.Valid.lower`](../ThreeBody/ActionClock.lean#L112)
* [`Dilation.Valid.positive`](../ThreeBody/ActionClock.lean#L125)
* [`Flight.inertia_cap`](../ThreeBody/TrialBounds.lean#L17)
* [`Dilation.rescale`](../ThreeBody/TrialBounds.lean#L42)
* [`Dilation.square`](../ThreeBody/TrialBounds.lean#L58)
* [`Dilation.pair`](../ThreeBody/TrialBounds.lean#L68)
* [`Form.Jet.pulled`](../ThreeBody/TrialComparison.lean#L19)
* [`Dilation.compare_terms`](../ThreeBody/TrialComparison.lean#L43)
* [`Dilation.step_nonneg`](../ThreeBody/TrialComparison.lean#L60)
* [`Dilation.through_end`](../ThreeBody/TrialValue.lean#L48)
* [`Dilation.left_bound`](../ThreeBody/TrialValue.lean#L58)
* [`Dilation.nonnegative`](../ThreeBody/TrialValue.lean#L74)
* [`Dilation.estimate`](../ThreeBody/TrialValue.lean#L90)
* [`Dilation.trial`](../ThreeBody/TrialValue.lean#L106)
* [`Dilation.Test.interior`](../ThreeBody/ActionMinimum.lean#L53)
* [`Dilation.Test.quadratic`](../ThreeBody/ActionMinimum.lean#L73)
* [`Dilation.obstruction`](../ThreeBody/ActionMinimum.lean#L90)
* [`Schedule.minimum_test`](../ThreeBody/LateLaunch.lean#L36)
* [`Schedule.duplicate_bound`](../ThreeBody/LateLaunch.lean#L50)
* [`Collapse.duplicate_bound`](../ThreeBody/LateLaunch.lean#L68)
* [`Collapse.only_late`](../ThreeBody/LateLaunch.lean#L82)

### The exact count and a scalene example

* [`Sundman.Arc.late_size`](../ThreeBody/TwoNegative.lean#L22)
* [`Collapse.late_unique`](../ThreeBody/TwoNegative.lean#L45)
* [`exactly_two_negative`](../ThreeBody/TwoNegative.lean#L62)
* [`two_velocities`](../ThreeBody/TwoNegative.lean#L93)
* [`Masses.area_formula`](../ThreeBody/PhysicalDuration.lean#L31)
* [`Collapse.delay_bound`](../ThreeBody/PhysicalDuration.lean#L43)
* [`Unequal.geometry`](../ThreeBody/UnequalData.lean#L19)
* [`Unequal.scale`](../ThreeBody/UnequalData.lean#L44)
* [`Unequal.normalized`](../ThreeBody/UnequalData.lean#L49)
* [`Unequal.size_test`](../ThreeBody/UnequalData.lean#L54)
* [`Unequal.clock_scale`](../ThreeBody/UnequalData.lean#L62)
* [`Unequal.radius`](../ThreeBody/UnequalData.lean#L74)
* [`Unequal.times`](../ThreeBody/UnequalData.lean#L89)
* [`Unequal.exclusion`](../ThreeBody/UnequalLaunch.lean#L19)
* [`Unequal.expanding`](../ThreeBody/UnequalLaunch.lean#L28)
* [`Unequal.shrinking`](../ThreeBody/UnequalLaunch.lean#L41)
* [`Unequal.count`](../ThreeBody/UnequalLaunch.lean#L52)
* [`Unequal.diagram`](../ThreeBody/UnequalLaunch.lean#L62)

### The geometry of a direct fall

* [`Sundman.tangent_eq`](../ThreeBody/ShapeEquality.lean#L13)
* [`Sundman.weighted_eq`](../ThreeBody/ShapeEquality.lean#L21)
* [`Sundman.minimum_iff`](../ThreeBody/ShapeEquality.lean#L52)
* [`Sundman.frame_minimum`](../ThreeBody/ShapeEquality.lean#L63)
* [`BestShape.force`](../ThreeBody/ShapeComparison.lean#L32)
* [`Euler.Path.kinetic_gap`](../ThreeBody/ShapeComparison.lean#L72)
* [`Form.tensor_square`](../ThreeBody/ShapeComparison.lean#L85)
* [`Flight.positive_size`](../ThreeBody/ShapeDrift.lean#L29)
* [`Flight.drift_deriv`](../ThreeBody/ShapeDrift.lean#L38)
* [`Flight.drift_estimate`](../ThreeBody/ShapeDrift.lean#L49)
* [`Flight.drift_mono`](../ThreeBody/ShapeDrift.lean#L74)
* [`Flight.drift_nonneg`](../ThreeBody/ShapeDrift.lean#L77)
* [`Flight.drift_le_end`](../ThreeBody/ShapeDrift.lean#L93)
* [`Euler.Path.scalar_tensor`](../ThreeBody/ShapeLock.lean#L17)
* [`Euler.Path.drift_zero`](../ThreeBody/ShapeLock.lean#L24)
* [`Flight.drift_locked`](../ThreeBody/ShapeLock.lean#L39)
* [`Flight.drift_terminal`](../ThreeBody/ShapeLock.lean#L48)
* [`Flight.terminal_radial`](../ThreeBody/ShapeLock.lean#L70)
* [`Flight.radial_minimizes`](../ThreeBody/ShapeLock.lean#L73)
* [`Variational.independent.perp`](../ThreeBody/ShapeReference.lean#L14)
* [`triangle.equilateral_exists`](../ThreeBody/ShapeReference.lean#L28)
* [`Sundman.best`](../ThreeBody/ShapeReference.lean#L57)
* [`Sundman.Radial.kinetic`](../ThreeBody/RadialStart.lean#L21)
* [`Sundman.Radial.inward`](../ThreeBody/RadialStart.lean#L24)
* [`Sundman.Radial.rate_eq`](../ThreeBody/RadialStart.lean#L34)
* [`Sundman.Radial.projected`](../ThreeBody/RadialStart.lean#L37)
* [`Sundman.Radial.unique`](../ThreeBody/RadialStart.lean#L43)
* [`Sundman.Radial.signs`](../ThreeBody/RadialStart.lean#L48)
* [`Sundman.Radial.two`](../ThreeBody/RadialStart.lean#L54)
* [`Sundman.Radial.of_equality`](../ThreeBody/RadialStart.lean#L65)
* [`Sundman.Radial.of_rest`](../ThreeBody/RadialStart.lean#L80)
* [`Collapse.radial_of_equilateral`](../ThreeBody/EquilateralOnly.lean#L20)
* [`Collapse.equilateral_of_radial`](../ThreeBody/EquilateralOnly.lean#L33)
* [`Collapse.radial_iff`](../ThreeBody/EquilateralOnly.lean#L49)
* [`Collapse.strict_kinetic`](../ThreeBody/EquilateralOnly.lean#L54)
* [`Placement.equilateral_floor`](../ThreeBody/EquilateralOnly.lean#L65)
* [`Placement.floor_iff`](../ThreeBody/EquilateralOnly.lean#L72)
* [`Placement.strict_lower`](../ThreeBody/EquilateralOnly.lean#L79)
* [`Collapse.product_order`](../ThreeBody/EquilateralCount.lean#L18)
* [`Sundman.equilateral_rest`](../ThreeBody/EquilateralCount.lean#L39)
* [`Sundman.equilateral_pair`](../ThreeBody/EquilateralCount.lean#L59)
* [`Sundman.radial_negative`](../ThreeBody/RadialDecision.lean#L15)
* [`Sundman.radial_decision`](../ThreeBody/RadialDecision.lean#L44)
* [`Sundman.rest_decision`](../ThreeBody/RadialDecision.lean#L59)
* [`Sundman.direct_equilateral_test`](../ThreeBody/RadialDecision.lean#L73)

### Timing a collapse from position and velocity

* [`Sundman.Arc.rest`](../ThreeBody/VelocityClock.lean#L30)
* [`Sundman.Arc.expanding`](../ThreeBody/VelocityClock.lean#L34)
* [`Sundman.Arc.change_mul`](../ThreeBody/VelocityClock.lean#L45)
* [`Sundman.Arc.change_nonneg`](../ThreeBody/VelocityClock.lean#L53)
* [`Sundman.Arc.change_zero`](../ThreeBody/VelocityClock.lean#L84)
* [`Sundman.Arc.reading_deriv`](../ThreeBody/VelocityMonotone.lean#L14)
* [`Sundman.Arc.reading_cont`](../ThreeBody/VelocityMonotone.lean#L32)
* [`Sundman.Arc.estimate_cont`](../ThreeBody/VelocityMonotone.lean#L42)
* [`Sundman.Arc.estimate_deriv`](../ThreeBody/VelocityMonotone.lean#L46)
* [`Sundman.Arc.estimate_mono`](../ThreeBody/VelocityMonotone.lean#L59)
* [`Sundman.Arc.anomaly`](../ThreeBody/VelocityDeadline.lean#L13)
* [`Sundman.Arc.reading_exact`](../ThreeBody/VelocityDeadline.lean#L31)
* [`Sundman.Arc.reading_le`](../ThreeBody/VelocityDeadline.lean#L40)
* [`Sundman.Arc.estimate_le`](../ThreeBody/VelocityDeadline.lean#L66)
* [`Sundman.Arc.exact_inside`](../ThreeBody/ClockEquality.lean#L19)
* [`Sundman.Arc.exact_start`](../ThreeBody/ClockEquality.lean#L42)
* [`Sundman.Total.potential_input`](../ThreeBody/PhysicalClock.lean#L21)
* [`Sundman.Total.radial_input`](../ThreeBody/PhysicalClock.lean#L28)
* [`Sundman.Total.velocity_deadline`](../ThreeBody/PhysicalClock.lean#L44)
* [`Sundman.Total.deadline_rigid`](../ThreeBody/PhysicalClock.lean#L53)
* [`Collapse.velocity_deadline`](../ThreeBody/PhysicalClock.lean#L71)
* [`Flight.radial_clock_deriv`](../ThreeBody/EquilateralTime.lean#L21)
* [`Flight.radial_clock_upper`](../ThreeBody/EquilateralTime.lean#L41)
* [`Collapse.equilateral_time`](../ThreeBody/EquilateralTime.lean#L77)
* [`Sundman.Arc.excess_zero`](../ThreeBody/KeplerEquality.lean#L19)
* [`Sundman.Arc.zero_ordinary`](../ThreeBody/KeplerEquality.lean#L34)
* [`Sundman.Arc.equality`](../ThreeBody/KeplerEquality.lean#L47)
* [`Sundman.Total.contact`](../ThreeBody/StrictSize.lean#L20)
* [`Sundman.Total.strict_size`](../ThreeBody/StrictSize.lean#L32)
* [`Sundman.Total.strict_interval`](../ThreeBody/StrictSize.lean#L37)
* [`Placement.lower_at_contact`](../ThreeBody/StrictSize.lean#L61)
* [`Placement.strict_upper`](../ThreeBody/StrictSize.lean#L73)
* [`Placement.strict_range`](../ThreeBody/StrictSize.lean#L88)
* [`Placement.two_at_peak`](../ThreeBody/StrictSize.lean#L94)

### Exact launch counts, velocities and times

* [`one_arrival`](../ThreeBody/LaunchCounts.lean#L20)
* [`two_arrivals`](../ThreeBody/LaunchCounts.lean#L30)
* [`equilateral_diagram`](../ThreeBody/LaunchCounts.lean#L43)
* [`Trace.curvature_set`](../ThreeBody/LaunchCounts.lean#L67)
* [`Trace.exact_two`](../ThreeBody/LaunchCounts.lean#L71)
* [`Trace.equilateral_curvature`](../ThreeBody/LaunchCounts.lean#L80)
* [`Masses.center_attach`](../ThreeBody/RadialFormula.lean#L16)
* [`Masses.launch_center`](../ThreeBody/RadialFormula.lean#L26)
* [`Masses.launch_radial`](../ThreeBody/RadialFormula.lean#L29)
* [`Masses.launch_energy`](../ThreeBody/RadialFormula.lean#L32)
* [`Masses.rate_iff`](../ThreeBody/RadialFormula.lean#L39)
* [`Sundman.radial_launch`](../ThreeBody/RadialFormula.lean#L55)
* [`Sundman.negative_formula`](../ThreeBody/RadialFormula.lean#L67)
* [`UnitTriangle.binding`](../ThreeBody/UnitNegative.lean#L14)
* [`UnitTriangle.square`](../ThreeBody/UnitNegative.lean#L22)
* [`UnitTriangle.gravity`](../ThreeBody/UnitNegative.lean#L24)
* [`UnitTriangle.l_sq`](../ThreeBody/UnitNegative.lean#L31)
* [`UnitTriangle.key`](../ThreeBody/UnitNegative.lean#L35)
* [`UnitTriangle.key_rest`](../ThreeBody/UnitNegative.lean#L40)
* [`UnitTriangle.centered`](../ThreeBody/UnitNegative.lean#L48)
* [`UnitTriangle.at_rate`](../ThreeBody/UnitNegative.lean#L52)
* [`UnitTriangle.inward_reading`](../ThreeBody/UnitNegative.lean#L57)
* [`UnitTriangle.outward_reading`](../ThreeBody/UnitNegative.lean#L69)
* [`UnitTriangle.from_rest`](../ThreeBody/UnitNegative.lean#L82)
* [`UnitTriangle.inwards`](../ThreeBody/UnitNegative.lean#L95)
* [`UnitTriangle.outwards`](../ThreeBody/UnitNegative.lean#L103)

### A shape test in the starting positions and velocities

* [`Round.mix_self`](../ThreeBody/ShapeForms.lean#L33)
* [`Round.mix_change`](../ThreeBody/ShapeForms.lean#L37)
* [`Round.gram_change`](../ThreeBody/ShapeForms.lean#L42)
* [`Round.variation_change`](../ThreeBody/ShapeForms.lean#L51)
* [`Round.numerator_change`](../ThreeBody/ShapeForms.lean#L64)
* [`Round.numerator_tensor`](../ThreeBody/ShapeForms.lean#L72)
* [`Round.half_eq`](../ThreeBody/TriangleScore.lean#L26)
* [`Round.half_pos`](../ThreeBody/TriangleScore.lean#L32)
* [`Round.det_pos`](../ThreeBody/TriangleScore.lean#L36)
* [`Round.score_eq`](../ThreeBody/TriangleScore.lean#L38)
* [`Round.score_range`](../ThreeBody/TriangleScore.lean#L50)
* [`Round.perfect`](../ThreeBody/TriangleScore.lean#L56)
* [`Round.model_eq`](../ThreeBody/TriangleScore.lean#L70)
* [`Round.model_factor`](../ThreeBody/TriangleScore.lean#L79)
* [`Gaps.shape_y`](../ThreeBody/ShapeGain.lean#L20)
* [`Gaps.shape_sides`](../ThreeBody/ShapeGain.lean#L26)
* [`Gaps.shape_jet`](../ThreeBody/ShapeGain.lean#L32)
* [`Gaps.gain_eq`](../ThreeBody/ShapeGain.lean#L38)
* [`Flight.gain_eq`](../ThreeBody/ShapeGain.lean#L48)
* [`Collapse.shape_test`](../ThreeBody/ShapeGain.lean#L59)
* [`Round.gain_distances`](../ThreeBody/ScoreDerivative.lean#L21)
* [`Round.gain_radial`](../ThreeBody/ScoreDerivative.lean#L36)
* [`Round.det_half`](../ThreeBody/ScoreDerivative.lean#L41)
* [`Round.score_deriv`](../ThreeBody/ScoreDerivative.lean#L61)
* [`Collapse.gain_sign`](../ThreeBody/RoundFall.lean#L19)
* [`Fall.tail`](../ThreeBody/RoundFall.lean#L31)
* [`Fall.later`](../ThreeBody/RoundFall.lean#L55)
* [`Fall.score_slope`](../ThreeBody/RoundFall.lean#L59)
* [`Fall.score_sign`](../ThreeBody/RoundFall.lean#L66)
* [`Fall.score_mono`](../ThreeBody/RoundFall.lean#L77)
* [`Fall.score_strict`](../ThreeBody/RoundFall.lean#L89)

### How quickly must the triangle change shape?

* [`Round.pair_bound`](../ThreeBody/ShapeForce.lean#L14)
* [`Round.pair_sum`](../ThreeBody/ShapeForce.lean#L32)
* [`Round.combine`](../ThreeBody/ShapeForce.lean#L65)
* [`Round.force_bound`](../ThreeBody/ShapeForce.lean#L73)
* [`Gaps.term`](../ThreeBody/PhysicalShapeForce.lean#L18)
* [`Gaps.quadratic`](../ThreeBody/PhysicalShapeForce.lean#L25)
* [`Gaps.force_reference`](../ThreeBody/PhysicalShapeForce.lean#L35)
* [`Masses.light_pos`](../ThreeBody/PhysicalShapeForce.lean#L54)
* [`Masses.factor_pos`](../ThreeBody/PhysicalShapeForce.lean#L59)
* [`Masses.light_le`](../ThreeBody/PhysicalShapeForce.lean#L61)
* [`Masses.factor_eq`](../ThreeBody/PhysicalShapeForce.lean#L66)
* [`Masses.force_spread`](../ThreeBody/PhysicalShapeForce.lean#L93)
* [`Masses.shape_rate_eq`](../ThreeBody/ShapePressure.lean#L25)
* [`Masses.small`](../ThreeBody/ShapePressure.lean#L32)
* [`Masses.large`](../ThreeBody/ShapePressure.lean#L42)
* [`Flight.shape_rate`](../ThreeBody/ShapePressure.lean#L66)
* [`Flight.drift_force`](../ThreeBody/ShapePressure.lean#L83)
* [`Round.open_barrier`](../ThreeBody/ShapeBarrier.lean#L15)
* [`Round.barrier_rate`](../ThreeBody/ShapeBarrier.lean#L47)
* [`Masses.scale_ge`](../ThreeBody/ShapeEnergy.lean#L21)
* [`Masses.scale_bound`](../ThreeBody/ShapeEnergy.lean#L24)
* [`Masses.scale_one`](../ThreeBody/ShapeEnergy.lean#L29)
* [`Flight.size_le_start`](../ThreeBody/ShapeEnergy.lean#L39)
* [`Flight.radial_limit`](../ThreeBody/ShapeEnergy.lean#L49)
* [`Round.ref_pos`](../ThreeBody/RateInputs.lean#L17)
* [`Collapse.pressure`](../ThreeBody/RateInputs.lean#L23)
* [`Flight.drift_estimate_physical`](../ThreeBody/RateInputs.lean#L51)
* [`Flight.drift_rule`](../ThreeBody/RateInputs.lean#L88)
* [`Fall.missing_deriv`](../ThreeBody/ShapeComparisonRate.lean#L24)
* [`Fall.missing_end`](../ThreeBody/ShapeComparisonRate.lean#L32)
* [`Fall.scalar_readings`](../ThreeBody/ShapeComparisonRate.lean#L38)
* [`Fall.rate_lower`](../ThreeBody/ShapeComparisonRate.lean#L99)
* [`Flight.drift_limit`](../ThreeBody/ShapeLaunch.lean#L17)
* [`Fall.shape_bound`](../ThreeBody/ShapeLaunch.lean#L62)
* [`Collapse.quantitative`](../ThreeBody/ShapeLaunch.lean#L71)
* [`Collapse.shape_speed`](../ThreeBody/ShapeLaunch.lean#L78)

### A power bound and the limiting shape at collision

* [`Masses.exponent_exists`](../ThreeBody/ShapeExponent.lean#L19)
* [`Masses.exponent.pos`](../ThreeBody/ShapeExponent.lean#L23)
* [`Collapse.shape_differential`](../ThreeBody/ShapeExponent.lean#L29)
* [`Round.dev_nonneg`](../ThreeBody/ShapeExponent.lean#L65)
* [`Round.dev_eq_zero`](../ThreeBody/ShapeExponent.lean#L68)
* [`Round.quotient_step`](../ThreeBody/ShapeDecay.lean#L17)
* [`Fall.ratio_step`](../ThreeBody/ShapeDecay.lean#L46)
* [`Fall.ratio_mono`](../ThreeBody/ShapeDecay.lean#L59)
* [`Fall.shape_decay`](../ThreeBody/ShapeDecay.lean#L84)
* [`Round.side_error`](../ThreeBody/ShapeLimit.lean#L20)
* [`Fall.zero_size`](../ThreeBody/ShapeLimit.lean#L41)
* [`Fall.deviation_limit`](../ThreeBody/ShapeLimit.lean#L48)
* [`Fall.round_limit`](../ThreeBody/ShapeLimit.lean#L65)
* [`Fall.ratio_limit`](../ThreeBody/ShapeLimit.lean#L74)
* [`Fall.side_limits`](../ThreeBody/ShapeLimit.lean#L89)
* [`Fall.shape_limit`](../ThreeBody/ShapeLimit.lean#L97)

### A launch that approaches the right shape too slowly

* [`Unequal.sides_close`](../ThreeBody/SlowTriangle.lean#L23)
* [`Unequal.slow_spin`](../ThreeBody/SlowTriangle.lean#L30)
* [`Unequal.slow_inward`](../ThreeBody/SlowTriangle.lean#L35)
* [`Unequal.slow_kinetic`](../ThreeBody/SlowTriangle.lean#L40)
* [`Unequal.score_data`](../ThreeBody/SlowTriangle.lean#L46)
* [`Unequal.slow_gain`](../ThreeBody/SlowTriangle.lean#L56)
* [`Unequal.slow_reading`](../ThreeBody/SlowTriangle.lean#L63)
* [`Unequal.shortfall`](../ThreeBody/SlowTriangle.lean#L69)
* [`Unequal.too_slow`](../ThreeBody/SlowTriangle.lean#L76)
* [`Unequal.multiplier_pos`](../ThreeBody/SlowTriangle.lean#L84)
* [`Unequal.target`](../ThreeBody/SlowTriangle.lean#L89)
* [`Unequal.exclusion_by_shape`](../ThreeBody/SlowTriangle.lean#L94)
* [`Unequal.all_shortening`](../ThreeBody/SlowTriangle.lean#L107)
* [`Unequal.alternatives`](../ThreeBody/SlowTriangle.lean#L118)

### A sharp boundary for the inward speed

* [`Sundman.defect_eq`](../ThreeBody/BindingGap.lean#L14)
* [`Sundman.defect_nonneg`](../ThreeBody/BindingGap.lean#L20)
* [`Sundman.defect_zero`](../ThreeBody/BindingGap.lean#L23)
* [`Sundman.weighted_gap`](../ThreeBody/BindingGap.lean#L30)
* [`Sundman.weighted_rigid`](../ThreeBody/BindingGap.lean#L37)
* [`Sundman.binding_rigid`](../ThreeBody/BindingGap.lean#L69)
* [`Sundman.binding_strict`](../ThreeBody/BindingGap.lean#L80)
* [`Sundman.Approach.radial_rigidity`](../ThreeBody/RadialEquality.lean#L21)
* [`Sundman.Approach.radial_initial`](../ThreeBody/RadialEquality.lean#L48)
* [`Sundman.EventuallyCollides.rigid`](../ThreeBody/RadialEquality.lean#L65)
* [`Sundman.exclude_boundary`](../ThreeBody/RadialEquality.lean#L83)

### Exact rational and radical arithmetic for launch data

* [`Exact.rational_correct`](../ThreeBody/ExactRadicals.lean#L35)
* [`Exact.signs`](../ThreeBody/ExactRadicals.lean#L64)
* [`Exact.Correct.extend`](../ThreeBody/ExactRadicals.lean#L86)
* [`Exact.negative_iff`](../ThreeBody/ExactSign.lean#L15)
* [`Exact.ordering_iff`](../ThreeBody/ExactSign.lean#L30)
* [`Exact.sub_cast`](../ThreeBody/ExactGeometry.lean#L37)
* [`Exact.dot_cast`](../ThreeBody/ExactGeometry.lean#L41)
* [`Exact.sq_cast`](../ThreeBody/ExactGeometry.lean#L46)
* [`Exact.x_cast`](../ThreeBody/ExactGeometry.lean#L56)
* [`Exact.y_cast`](../ThreeBody/ExactGeometry.lean#L58)
* [`Exact.z_cast`](../ThreeBody/ExactGeometry.lean#L60)
* [`Exact.det_cast`](../ThreeBody/ExactGeometry.lean#L63)
* [`Exact.regular_iff`](../ThreeBody/ExactGeometry.lean#L69)
* [`Exact.equilateral_iff`](../ThreeBody/ExactGeometry.lean#L75)
* [`Exact.Parameters.total_cast`](../ThreeBody/ExactGeometry.lean#L96)
* [`Exact.Parameters.ab_cast`](../ThreeBody/ExactGeometry.lean#L97)
* [`Exact.Parameters.bc_cast`](../ThreeBody/ExactGeometry.lean#L99)
* [`Exact.Parameters.ac_cast`](../ThreeBody/ExactGeometry.lean#L101)
* [`Exact.Parameters.weight_cast`](../ThreeBody/ExactGeometry.lean#L103)
* [`Exact.Parameters.light_cast`](../ThreeBody/ExactGeometry.lean#L105)
* [`Exact.Parameters.factor_cast`](../ThreeBody/ExactGeometry.lean#L107)
* [`Exact.Parameters.gravity_cast`](../ThreeBody/ExactGeometry.lean#L109)
* [`Exact.gain_cast`](../ThreeBody/ExactReadings.lean#L19)
* [`Exact.score_cast`](../ThreeBody/ExactReadings.lean#L28)
* [`Exact.Parameters.relative_cast`](../ThreeBody/ExactReadings.lean#L45)
* [`Exact.Parameters.size_cast`](../ThreeBody/ExactReadings.lean#L52)
* [`Exact.Parameters.inward_cast`](../ThreeBody/ExactReadings.lean#L55)
* [`Exact.Parameters.shapeRate_cast`](../ThreeBody/ExactReadings.lean#L60)
* [`Exact.Parameters.size_pos`](../ThreeBody/ExactReadings.lean#L67)
* [`Exact.Parameters.spin_cast`](../ThreeBody/ExactReadings.lean#L77)
* [`Exact.Parameters.spin_exclusion`](../ThreeBody/ExactReadings.lean#L86)
* [`Exact.Parameters.compare_correct`](../ThreeBody/ExactEnergy.lean#L26)
* [`Exact.Parameters.energy_correct`](../ThreeBody/ExactEnergy.lean#L61)

### Which velocities can lead to collapse?

* [`Exact.Parameters.direct_implies_total`](../ThreeBody/ExactRadial.lean#L17)
* [`Exact.Parameters.radial_iff`](../ThreeBody/ExactRadial.lean#L23)
* [`Exact.Parameters.radial_or_equal`](../ThreeBody/ExactRadial.lean#L43)
* [`Exact.Parameters.accepts_sound`](../ThreeBody/ExactRadial.lean#L61)
* [`Exact.Parameters.equilateral_total`](../ThreeBody/ExactRadial.lean#L67)
* [`Exact.Parameters.slow_iff`](../ThreeBody/ExactThresholds.lean#L18)
* [`Exact.Parameters.too_slow`](../ThreeBody/ExactThresholds.lean#L34)
* [`Exact.Parameters.not_inward`](../ThreeBody/ExactThresholds.lean#L40)
* [`Exact.Parameters.positive_gain`](../ThreeBody/ExactThresholds.lean#L47)
* [`Exact.Parameters.required_bound`](../ThreeBody/ExactThresholds.lean#L62)
* [`Exact.Parameters.shape_too_slow`](../ThreeBody/ExactThresholds.lean#L81)
* [`Exact.Parameters.correct`](../ThreeBody/ExactLaunch.lean#L66)
* [`Exact.Parameters.undecided_iff`](../ThreeBody/ExactLaunch.lean#L98)
* [`Exact.Parameters.outside_iff`](../ThreeBody/ExactLaunch.lean#L112)
* [`Exact.Parameters.direct_iff`](../ThreeBody/ExactLaunch.lean#L122)
* [`Exact.Parameters.complete`](../ThreeBody/ExactLaunch.lean#L135)

### How many direct launches are there at this energy?

* [`Exact.Parameters.level_offset`](../ThreeBody/ExactLevels.lean#L19)
* [`Exact.Parameters.level_negative`](../ThreeBody/ExactLevels.lean#L26)
* [`Exact.Parameters.level_size`](../ThreeBody/ExactLevels.lean#L34)
* [`Exact.Parameters.level_above`](../ThreeBody/ExactLevels.lean#L45)
* [`Exact.Parameters.level_two`](../ThreeBody/ExactLevels.lean#L51)
* [`Exact.Parameters.one_of_unique`](../ThreeBody/ExactLevels.lean#L62)
* [`Exact.Parameters.two_of_equilateral`](../ThreeBody/ExactLevels.lean#L72)
* [`Exact.Parameters.empty_below`](../ThreeBody/CountDecision.lean#L38)
* [`Exact.Parameters.pair_by_size`](../ThreeBody/CountDecision.lean#L51)
* [`Exact.Parameters.count_rule`](../ThreeBody/CountDecision.lean#L69)
* [`Exact.Parameters.count_correct`](../ThreeBody/ExactCount.lean#L21)
* [`Exact.Parameters.fits_iff`](../ThreeBody/ExactCount.lean#L41)
* [`Exact.Parameters.bindingComparison_correct`](../ThreeBody/ExactCount.lean#L59)
* [`Exact.Parameters.countAt_correct`](../ThreeBody/ExactCount.lean#L79)
* [`Exact.Examples.slow_answer`](../ThreeBody/ExactExamples.lean#L22)
* [`Exact.Examples.two_others`](../ThreeBody/ExactExamples.lean#L29)
* [`Exact.Examples.count_table`](../ThreeBody/ExactExamples.lean#L40)
* [`Exact.Examples.open_input`](../ThreeBody/ExactExamples.lean#L47)
* [`Exact.Examples.spatial`](../ThreeBody/ExactExamples.lean#L57)
* [`Exact.Examples.escape_boundary`](../ThreeBody/ExactExamples.lean#L70)
* [`Exact.Examples.boundary_answer`](../ThreeBody/ExactExamples.lean#L88)
* [`Exact.Examples.boundary_impossible`](../ThreeBody/ExactExamples.lean#L93)
* [`Exact.Examples.near_boundary`](../ThreeBody/ExactExamples.lean#L102)
* [`Exact.Examples.other_branches`](../ThreeBody/ExactExamples.lean#L109)
* [`Exact.Examples.one_remains`](../ThreeBody/ExactExamples.lean#L119)

### Stronger lower bounds on the speed of shape change

* [`Round.combine_at`](../ThreeBody/ShapeForce.lean#L38)
* [`Masses.force_spread_at`](../ThreeBody/PhysicalShapeForce.lean#L73)
* [`Flight.drift_estimate_at`](../ThreeBody/RateInputs.lean#L39)
* [`Flight.drift_rule_at`](../ThreeBody/RateInputs.lean#L60)
* [`Fall.rate_lower_at`](../ThreeBody/ShapeComparisonRate.lean#L45)
* [`Fall.shape_bound_at`](../ThreeBody/ShapeLaunch.lean#L24)
* [`Round.cap_pos`](../ThreeBody/ShapeEnvelope.lean#L14)
* [`Round.cap_le`](../ThreeBody/ShapeEnvelope.lean#L16)
* [`Round.pair_cap`](../ThreeBody/ShapeEnvelope.lean#L22)
* [`Round.all_caps`](../ThreeBody/ShapeEnvelope.lean#L40)
* [`Round.multiplier_zero`](../ThreeBody/ShapeEnvelope.lean#L57)
* [`Round.multiplier_pos`](../ThreeBody/ShapeEnvelope.lean#L59)
* [`Round.multiplier_lower`](../ThreeBody/ShapeEnvelope.lean#L64)
* [`Round.force_at`](../ThreeBody/ShapeEnvelope.lean#L69)
* [`Round.cost_cont`](../ThreeBody/SharpBarrier.lean#L14)
* [`Round.sharp_barrier`](../ThreeBody/SharpBarrier.lean#L16)
* [`Round.base_cost`](../ThreeBody/SharpBarrier.lean#L37)
* [`Round.base_coeff`](../ThreeBody/SharpBarrier.lean#L43)
* [`Round.ratio_bound`](../ThreeBody/SharpLaunch.lean#L16)
* [`Round.demand_le`](../ThreeBody/SharpLaunch.lean#L28)
* [`Collapse.improved`](../ThreeBody/SharpLaunch.lean#L43)
* [`Collapse.ratio_test`](../ThreeBody/SharpLaunch.lean#L51)
* [`Collapse.demand_test`](../ThreeBody/SharpLaunch.lean#L63)

### Exact speed exclusions along a whole family of velocities

* [`Exact.mixed_iff`](../ThreeBody/MixedRoots.lean#L17)
* [`Exact.multiplier_formula`](../ThreeBody/MixedRoots.lean#L30)
* [`Exact.demand_formula`](../ThreeBody/MixedRoots.lean#L41)
* [`Exact.Parameters.lessThan_iff`](../ThreeBody/DemandCompare.lean#L26)
* [`Exact.Parameters.insufficient_iff`](../ThreeBody/DemandCompare.lean#L51)
* [`Exact.Parameters.ratio_cast`](../ThreeBody/RefinedLaunch.lean#L18)
* [`Exact.Parameters.improves_iff`](../ThreeBody/RefinedLaunch.lean#L25)
* [`Exact.Parameters.improved_exclusion`](../ThreeBody/RefinedLaunch.lean#L50)
* [`Exact.Parameters.resolve_correct`](../ThreeBody/RefinedLaunch.lean#L65)
* [`Exact.Parameters.preserves`](../ThreeBody/RefinedLaunch.lean#L71)
* [`Exact.Parameters.remaining_iff`](../ThreeBody/RefinedLaunch.lean#L74)
* [`Exact.Parameters.complete_resolve`](../ThreeBody/RefinedLaunch.lean#L82)
* [`Round.gain_scale`](../ThreeBody/VelocityRay.lean#L15)
* [`Masses.scale_inward`](../ThreeBody/VelocityRay.lean#L25)
* [`Masses.scale_spread`](../ThreeBody/VelocityRay.lean#L29)
* [`Masses.scale_ratio`](../ThreeBody/VelocityRay.lean#L34)
* [`Masses.scale_energy_mono`](../ThreeBody/VelocityRay.lean#L42)
* [`Masses.scale_mono`](../ThreeBody/VelocityRay.lean#L51)
* [`exclude_below`](../ThreeBody/VelocityRay.lean#L62)
* [`exclude_above`](../ThreeBody/VelocityRay.lean#L80)
* [`Exact.embed_scale`](../ThreeBody/ExactRay.lean#L14)
* [`Exact.Parameters.lower_ray`](../ThreeBody/ExactRay.lean#L28)
* [`Exact.Parameters.upper_ray`](../ThreeBody/ExactRay.lean#L42)
* [`Exact.Parameters.below_endpoint`](../ThreeBody/ExactRay.lean#L51)
* [`Exact.Parameters.above_endpoint`](../ThreeBody/ExactRay.lean#L59)
* [`Exact.Examples.doubled_answer`](../ThreeBody/SpeedInterval.lean#L13)
* [`Exact.Examples.doubled`](../ThreeBody/SpeedInterval.lean#L16)
* [`Exact.Examples.unresolved`](../ThreeBody/SpeedInterval.lean#L24)
* [`Exact.Examples.checks_low`](../ThreeBody/SpeedInterval.lean#L32)
* [`Exact.Examples.checks_high`](../ThreeBody/SpeedInterval.lean#L35)
* [`Exact.Examples.neighboring_checks`](../ThreeBody/SpeedInterval.lean#L38)
* [`Exact.Examples.no_direct_low`](../ThreeBody/SpeedInterval.lean#L45)
* [`Exact.Examples.no_total_high`](../ThreeBody/SpeedInterval.lean#L51)
* [`Exact.Examples.window`](../ThreeBody/SpeedInterval.lean#L55)

### How a side turns during the motion

* [`Axis.mass_pos`](../ThreeBody/PairAxes.lean#L32)
* [`Axis.y_eq`](../ThreeBody/PairAxes.lean#L35)
* [`Axis.area_eq`](../ThreeBody/PairAxes.lean#L40)
* [`Axis.positive`](../ThreeBody/PairAxes.lean#L48)
* [`Axis.projection`](../ThreeBody/PairAxes.lean#L52)
* [`Axis.closer`](../ThreeBody/PairAxes.lean#L60)
* [`Axis.weighted`](../ThreeBody/PairSpin.lean#L17)
* [`Axis.resolution`](../ThreeBody/PairSpin.lean#L29)
* [`Axis.resolved`](../ThreeBody/PairSpin.lean#L56)
* [`Axis.accel`](../ThreeBody/PairForce.lean#L22)
* [`Axis.force_pos`](../ThreeBody/PairForce.lean#L28)
* [`Axis.area_deriv`](../ThreeBody/PairTurn.lean#L22)
* [`Axis.root_deriv`](../ThreeBody/PairTurn.lean#L29)
* [`Axis.turn_deriv`](../ThreeBody/PairTurn.lean#L36)
* [`Axis.momentum_deriv`](../ThreeBody/PairTurn.lean#L45)
* [`Axis.shear_deriv`](../ThreeBody/PairTurn.lean#L54)
* [`Axis.barrier`](../ThreeBody/PairBarrier.lean#L15)
* [`Axis.opposite`](../ThreeBody/PairBarrier.lean#L48)
* [`Axis.area_score`](../ThreeBody/PairLimit.lean#L17)
* [`Axis.shear_formula`](../ThreeBody/PairLimit.lean#L28)
* [`Axis.target_nonpos`](../ThreeBody/PairLimit.lean#L37)
* [`Axis.limit`](../ThreeBody/PairLimit.lean#L42)
* [`Axis.axes_deriv`](../ThreeBody/PairArc.lean#L20)
* [`Axis.of_fall`](../ThreeBody/PairArc.lean#L35)
* [`Axis.Segment.continuous`](../ThreeBody/PairArc.lean#L51)
* [`Axis.Segment.equations`](../ThreeBody/PairArc.lean#L69)
* [`Axis.slope_nonneg`](../ThreeBody/PairCriterion.lean#L15)
* [`Axis.torque_nonneg`](../ThreeBody/PairCriterion.lean#L21)
* [`Axis.Segment.outward`](../ThreeBody/PairCriterion.lean#L28)
* [`Fall.turn_required`](../ThreeBody/PairCriterion.lean#L36)
* [`Collapse.turn_test`](../ThreeBody/PairCriterion.lean#L47)
* [`Axis.turn_scale`](../ThreeBody/PairCriterion.lean#L55)
* [`Axis.exclude_line`](../ThreeBody/PairCriterion.lean#L60)
* [`Unequal.projection_position`](../ThreeBody/UnequalTurn.lean#L15)
* [`Unequal.pair_velocity`](../ThreeBody/UnequalTurn.lean#L23)
* [`Unequal.necessary_turn`](../ThreeBody/UnequalTurn.lean#L30)
* [`Unequal.no_pair_radial`](../ThreeBody/UnequalTurn.lean#L34)
* [`Unequal.all_speeds`](../ThreeBody/UnequalTurn.lean#L43)
* [`Unequal.other_solution`](../ThreeBody/UnequalTurn.lean#L46)
* [`Relabel.cycle_rank`](../ThreeBody/Relabel.lean#L23)
* [`Relabel.flip_rank`](../ThreeBody/Relabel.lean#L34)
* [`Relabel.pull_swap`](../ThreeBody/Relabel.lean#L42)
* [`Relabel.cycle_accel`](../ThreeBody/Relabel.lean#L45)
* [`Relabel.flip_accel`](../ThreeBody/Relabel.lean#L50)
* [`Relabel.cycle_fall`](../ThreeBody/Relabel.lean#L55)
* [`Relabel.flip_fall`](../ThreeBody/Relabel.lean#L68)
* [`Relabel.cycle_direct`](../ThreeBody/Relabel.lean#L81)
* [`Relabel.flip_direct`](../ThreeBody/Relabel.lean#L86)

### The middle side and a test for the other two sides

* [`Axis.high_pos`](../ThreeBody/PairBand.lean#L17)
* [`Axis.low_high`](../ThreeBody/PairBand.lean#L19)
* [`Axis.high_anti`](../ThreeBody/PairBand.lean#L24)
* [`Axis.low_mono`](../ThreeBody/PairBand.lean#L29)
* [`Axis.band_anti`](../ThreeBody/PairBand.lean#L37)
* [`Axis.band_bound`](../ThreeBody/PairBand.lean#L52)
* [`Axis.band_one`](../ThreeBody/PairBand.lean#L59)
* [`Axis.normal_pos`](../ThreeBody/PairThreshold.lean#L18)
* [`Axis.normalized`](../ThreeBody/PairThreshold.lean#L21)
* [`Axis.threshold_anti`](../ThreeBody/PairThreshold.lean#L32)
* [`Axis.threshold_one`](../ThreeBody/PairThreshold.lean#L36)
* [`Axis.threshold_contact`](../ThreeBody/PairThreshold.lean#L42)
* [`Axis.torque_pos`](../ThreeBody/PairThreshold.lean#L53)
* [`Axis.above_threshold`](../ThreeBody/PairThreshold.lean#L66)
* [`Axis.square_test`](../ThreeBody/TurningSide.lean#L19)
* [`Axis.between`](../ThreeBody/TurningSide.lean#L31)
* [`Axis.root_score`](../ThreeBody/TurningSide.lean#L55)
* [`Axis.threshold_iff`](../ThreeBody/TurningSide.lean#L62)
* [`Fall.turn_bound`](../ThreeBody/MiddleDirection.lean#L15)
* [`Axis.direction_eq`](../ThreeBody/MiddleDirection.lean#L36)
* [`Collapse.side_test`](../ThreeBody/MiddleDirection.lean#L41)
* [`Collapse.middle_side`](../ThreeBody/MiddleDirection.lean#L54)
* [`Collapse.middle_nonradial`](../ThreeBody/MiddleDirection.lean#L59)

### Testing all six orientations with exact inputs

* [`Exact.direction_cast`](../ThreeBody/ExactDirection.lean#L19)
* [`Exact.forced_iff`](../ThreeBody/ExactDirection.lean#L28)
* [`Exact.Parameters.side_exclusion`](../ThreeBody/ExactDirection.lean#L39)
* [`Exact.Parameters.rotate_direct`](../ThreeBody/ExactDirection.lean#L49)
* [`Exact.Parameters.reverse_direct`](../ThreeBody/ExactDirection.lean#L54)
* [`Exact.Parameters.pair_exclusion`](../ThreeBody/ExactDirection.lean#L62)
* [`Exact.Parameters.turn_exclusion`](../ThreeBody/ExactDirection.lean#L72)
* [`Exact.Parameters.assess_correct`](../ThreeBody/Assess.lean#L16)
* [`Exact.Parameters.keeps`](../ThreeBody/Assess.lean#L22)
* [`Exact.Parameters.assess_undecided`](../ThreeBody/Assess.lean#L25)
* [`Exact.Parameters.complete_assess`](../ThreeBody/Assess.lean#L34)
* [`Exact.Parameters.zero_turn`](../ThreeBody/TurnExamples.lean#L12)
* [`Exact.Examples.side_fixed`](../ThreeBody/TurnExamples.lean#L27)
* [`Exact.Examples.all_multipliers`](../ThreeBody/TurnExamples.lean#L32)
* [`Exact.Examples.three_speeds`](../ThreeBody/TurnExamples.lean#L36)
* [`Exact.Examples.wrong_way`](../ThreeBody/TurnExamples.lean#L46)
* [`Exact.Examples.wrong_impossible`](../ThreeBody/TurnExamples.lean#L52)
* [`Exact.Examples.open_case`](../ThreeBody/TurnExamples.lean#L57)

### Newtonian motion from rest and uniqueness

* [`Release.flow_near`](../ThreeBody/LocalFlow.lean#L17)
* [`Release.pull_smooth`](../ThreeBody/NewtonDrop.lean#L19)
* [`Release.accel_regular`](../ThreeBody/NewtonDrop.lean#L24)
* [`Release.field_regular`](../ThreeBody/NewtonDrop.lean#L34)
* [`Release.field_smooth`](../ThreeBody/NewtonDrop.lean#L38)
* [`Release.nearby_triangle`](../ThreeBody/NewtonDrop.lean#L41)
* [`Release.from_rest`](../ThreeBody/NewtonDrop.lean#L56)
* [`Release.unique_regular`](../ThreeBody/DropUnique.lean#L12)
* [`Release.Drop.unique`](../ThreeBody/DropUnique.lean#L42)
* [`Release.Drop.columns`](../ThreeBody/DropSpin.lean#L19)
* [`Release.Drop.no_spin`](../ThreeBody/DropSpin.lean#L31)
* [`Release.Drop.segment`](../ThreeBody/DropSpin.lean#L41)
* [`Release.Drop.cycle`](../ThreeBody/DropSpin.lean#L49)
* [`Release.Drop.reverse`](../ThreeBody/DropSpin.lean#L60)

### A strict crossing before any alignment

* [`Release.rate_rest`](../ThreeBody/SideDifference.lean#L19)
* [`Release.curvature_rest`](../ThreeBody/SideDifference.lean#L20)
* [`Release.gap_cont`](../ThreeBody/SideDifference.lean#L24)
* [`Release.curvature_cont`](../ThreeBody/SideDifference.lean#L26)
* [`Release.arms_deriv`](../ThreeBody/SideDifference.lean#L33)
* [`Release.Drop.gap_deriv`](../ThreeBody/SideDifference.lean#L41)
* [`Release.Drop.rate_deriv`](../ThreeBody/SideDifference.lean#L48)
* [`Release.equal_arms`](../ThreeBody/SideDifference.lean#L59)
* [`Release.compare_zero`](../ThreeBody/SideGrowth.lean#L14)
* [`Release.Drop.rate_bound`](../ThreeBody/SideGrowth.lean#L22)
* [`Release.Drop.gap_bound`](../ThreeBody/SideGrowth.lean#L33)
* [`Release.Drop.unique_crossing`](../ThreeBody/SideGrowth.lean#L46)
* [`Release.Drop.restrict`](../ThreeBody/Reversal.lean#L29)
* [`Release.Extreme.near`](../ThreeBody/Reversal.lean#L35)
* [`Release.crossing_near`](../ThreeBody/Reversal.lean#L46)
* [`Release.force_order`](../ThreeBody/BentTriangle.lean#L18)
* [`Release.signed_curvature`](../ThreeBody/BentTriangle.lean#L29)
* [`Release.isosceles_near`](../ThreeBody/BentTriangle.lean#L47)
* [`Release.gap_inner`](../ThreeBody/ShiftApex.lean#L17)
* [`Release.gap_shift`](../ThreeBody/ShiftApex.lean#L24)
* [`Release.shift_tendsto`](../ThreeBody/ShiftApex.lean#L34)
* [`Release.actual_crossings`](../ThreeBody/ShiftApex.lean#L41)
* [`Release.exists_near`](../ThreeBody/ShiftApex.lean#L60)
* [`Release.scalene_of`](../ThreeBody/DropFamilies.lean#L21)
* [`Release.Reverses.separated`](../ThreeBody/DropFamilies.lean#L26)
* [`Release.tent_geometry`](../ThreeBody/DropFamilies.lean#L40)
* [`Release.shortest_pair`](../ThreeBody/DropFamilies.lean#L51)
* [`Release.longest_pair`](../ThreeBody/DropFamilies.lean#L60)

### The mass classification for side ordering

* [`Release.offset_cont`](../ThreeBody/DropOrder.lean#L16)
* [`Release.offset_iff`](../ThreeBody/DropOrder.lean#L23)
* [`Release.impulse_zero`](../ThreeBody/DropOrder.lean#L28)
* [`Release.Drop.outward`](../ThreeBody/DropOrder.lean#L31)
* [`Release.Drop.keep_order`](../ThreeBody/DropOrder.lean#L46)
* [`Release.Drop.equal_order`](../ThreeBody/DropOrder.lean#L54)
* [`Release.Drop.order_product`](../ThreeBody/DropOrder.lean#L58)
* [`Release.cycle_sides`](../ThreeBody/OrderingIff.lean#L35)
* [`Release.cycle_scalene`](../ThreeBody/OrderingIff.lean#L42)
* [`Release.gap_cycle`](../ThreeBody/OrderingIff.lean#L48)
* [`Release.gap_twice`](../ThreeBody/OrderingIff.lean#L52)
* [`Release.Drop.same_order`](../ThreeBody/OrderingIff.lean#L56)
* [`Release.keeps_arms_iff`](../ThreeBody/OrderingIff.lean#L67)
* [`Release.keeps_order_iff`](../ThreeBody/OrderingIff.lean#L79)

### A crossing time bounded from both sides

* [`Release.enclosed_curve`](../ThreeBody/EnclosedFlow.lean#L19)
* [`Release.confined`](../ThreeBody/EnclosedFlow.lean#L38)
* [`Release.Box.radius_val`](../ThreeBody/OrderBox.lean#L25)
* [`Release.Box.small_val`](../ThreeBody/OrderBox.lean#L26)
* [`Release.Box.lengths`](../ThreeBody/OrderBox.lean#L28)
* [`Release.Box.initial`](../ThreeBody/OrderBox.lean#L36)
* [`Release.Box.gap_initial`](../ThreeBody/OrderBox.lean#L46)
* [`Release.Box.component_bounds`](../ThreeBody/OrderBox.lean#L51)
* [`Release.Box.close`](../ThreeBody/OrderBox.lean#L59)
* [`Release.Box.lengths_near`](../ThreeBody/OrderBox.lean#L66)
* [`Release.Box.power_range`](../ThreeBody/BoxBounds.lean#L15)
* [`Release.Box.squares`](../ThreeBody/BoxBounds.lean#L19)
* [`Release.Box.cubes`](../ThreeBody/BoxBounds.lean#L29)
* [`Release.Box.rank`](../ThreeBody/BoxBounds.lean#L37)
* [`Release.Box.longest`](../ThreeBody/BoxBounds.lean#L49)
* [`Release.Box.small_force`](../ThreeBody/BoxBounds.lean#L53)
* [`Release.Box.acceleration`](../ThreeBody/BoxBounds.lean#L58)
* [`Release.Box.field_bound`](../ThreeBody/BoxBounds.lean#L67)
* [`Release.Box.formula`](../ThreeBody/BoxCurvature.lean#L15)
* [`Release.Box.speed_gap`](../ThreeBody/BoxCurvature.lean#L28)
* [`Release.Box.quotient_neg`](../ThreeBody/BoxCurvature.lean#L36)
* [`Release.Box.quotient_pos`](../ThreeBody/BoxCurvature.lean#L47)
* [`Release.Box.bending`](../ThreeBody/BoxCurvature.lean#L58)
* [`Release.Box.motion`](../ThreeBody/BoxCrossing.lean#L19)
* [`Release.Box.enclosure`](../ThreeBody/BoxCrossing.lean#L32)
* [`Release.Box.example_crossing`](../ThreeBody/BoxCrossing.lean#L44)

### Two time bounds from the changing triangle

* [`Release.swap_area`](../ThreeBody/JacobiRates.lean#L23)
* [`Release.recover`](../ThreeBody/JacobiRates.lean#L26)
* [`Release.recover_other`](../ThreeBody/JacobiRates.lean#L32)
* [`Release.components_eq`](../ThreeBody/JacobiRates.lean#L41)
* [`Release.Drop.resolve`](../ThreeBody/JacobiRates.lean#L49)
* [`Release.resolves`](../ThreeBody/JacobiRates.lean#L54)
* [`Release.impulse_eq`](../ThreeBody/JacobiRates.lean#L59)
* [`Release.coeff_diff`](../ThreeBody/JacobiRates.lean#L67)
* [`Release.rates_at`](../ThreeBody/JacobiRates.lean#L75)
* [`Release.Drop.coefficients`](../ThreeBody/JacobiRates.lean#L87)
* [`Release.apex_accel`](../ThreeBody/JacobiForce.lean#L19)
* [`Release.force_signs`](../ThreeBody/JacobiForce.lean#L26)
* [`Release.force_gap`](../ThreeBody/JacobiForce.lean#L46)
* [`Release.diagonal_rate`](../ThreeBody/JacobiRiccati.lean#L15)
* [`Release.base_riccati`](../ThreeBody/JacobiRiccati.lean#L38)
* [`Release.apex_riccati`](../ThreeBody/JacobiRiccati.lean#L52)
* [`Release.Expires.decreases`](../ThreeBody/ScalarDeadline.lean#L20)
* [`Release.Expires.clock_decreases`](../ThreeBody/ScalarDeadline.lean#L28)
* [`Release.Expires.weak_deadline`](../ThreeBody/ScalarDeadline.lean#L45)
* [`Release.Expires.deadline`](../ThreeBody/ScalarDeadline.lean#L54)
* [`Release.coeff_cont`](../ThreeBody/TriangleDeadline.lean#L15)
* [`Release.axes_cont`](../ThreeBody/TriangleDeadline.lean#L23)
* [`Release.two_clocks`](../ThreeBody/TriangleDeadline.lean#L28)
* [`Release.direct_deadlines`](../ThreeBody/TriangleDeadline.lean#L43)
* [`Release.Drop.rates_negative`](../ThreeBody/TriangleDeadline.lean#L50)
* [`Release.Drop.deadline`](../ThreeBody/TriangleDeadline.lean#L75)

### A side comparison that cannot reverse again

* [`Release.imbalance_zero`](../ThreeBody/DropStrain.lean#L18)
* [`Release.torque_negative`](../ThreeBody/DropStrain.lean#L21)
* [`Release.Drop.imbalance_deriv`](../ThreeBody/DropStrain.lean#L35)
* [`Release.Drop.pair_cont`](../ThreeBody/DropStrain.lean#L46)
* [`Release.Drop.moves`](../ThreeBody/DropStrain.lean#L61)
* [`Release.projection_rate`](../ThreeBody/TieRate.lean#L15)
* [`Release.tie_projection`](../ThreeBody/TieRate.lean#L24)
* [`Release.tie_positive`](../ThreeBody/TieRate.lean#L29)
* [`Release.rate_at_tie`](../ThreeBody/TieRate.lean#L49)
* [`Release.Drop.inward_tie`](../ThreeBody/TieRate.lean#L62)
* [`Release.first_upcrossing`](../ThreeBody/NoReturn.lean#L15)
* [`Release.Drop.guarded`](../ThreeBody/NoReturn.lean#L47)
* [`Release.Drop.no_return`](../ThreeBody/NoReturn.lean#L57)

### Keeping the three distances positive

* [`Release.Drop.energy`](../ThreeBody/ReleaseEnergy.lean#L16)
* [`Release.Drop.stationary`](../ThreeBody/ReleaseEnergy.lean#L34)
* [`Release.all_pos`](../ThreeBody/ReleaseEnergy.lean#L47)
* [`Release.least_pos`](../ThreeBody/ReleaseEnergy.lean#L55)
* [`Release.binding_upper`](../ThreeBody/ReleaseEnergy.lean#L58)
* [`Release.Drop.speed_limit`](../ThreeBody/ReleaseEnergy.lean#L71)
* [`Release.weight_pos`](../ThreeBody/SpinClearance.lean#L18)
* [`Release.clearance_pos`](../ThreeBody/SpinClearance.lean#L21)
* [`Release.pair_lower`](../ThreeBody/SpinClearance.lean#L24)
* [`Release.impulse_sq`](../ThreeBody/SpinClearance.lean#L32)
* [`Release.Drop.pair_clearance`](../ThreeBody/SpinClearance.lean#L40)
* [`Release.Drop.separation`](../ThreeBody/SpinClearance.lean#L55)
* [`Release.speed_lower`](../ThreeBody/ReleaseCompact.lean#L15)
* [`Release.Drop.velocity_bound`](../ThreeBody/ReleaseCompact.lean#L38)
* [`Release.Drop.travel`](../ThreeBody/ReleaseCompact.lean#L52)
* [`Release.safe_compact`](../ThreeBody/ReleaseCompact.lean#L65)
* [`Release.safe_regular`](../ThreeBody/ReleaseCompact.lean#L70)

### Reaching a regular first alignment

* [`Release.bounded_extension`](../ThreeBody/ContinueTime.lean#L12)
* [`Release.before`](../ThreeBody/ContinueTime.lean#L41)
* [`Release.after`](../ThreeBody/ContinueTime.lean#L45)
* [`Release.splice_derivative`](../ThreeBody/ContinueTime.lean#L50)
* [`Release.past_end`](../ThreeBody/RegularExit.lean#L36)
* [`Release.regular_exit`](../ThreeBody/RegularExit.lean#L76)
* [`Release.area_cont`](../ThreeBody/ReleaseWindow.lean#L20)
* [`Release.regular_near`](../ThreeBody/ReleaseWindow.lean#L23)
* [`Release.Drop.own`](../ThreeBody/ReleaseWindow.lean#L32)
* [`Release.Drop.extend`](../ThreeBody/ReleaseWindow.lean#L35)
* [`Release.Strong.committed`](../ThreeBody/ReleaseWindow.lean#L44)
* [`Release.Drop.bound_end`](../ThreeBody/ReleaseWindow.lean#L51)
* [`Release.Drop.window`](../ThreeBody/ReleaseWindow.lean#L73)
* [`Release.Drop.arrives`](../ThreeBody/Arrival.lean#L17)
* [`Release.Drop.restrict_to`](../ThreeBody/Arrival.lean#L25)
* [`Release.Drop.before_line`](../ThreeBody/Arrival.lean#L31)
* [`Release.Drop.at_line`](../ThreeBody/Arrival.lean#L40)
* [`Release.line_inner`](../ThreeBody/LineGeometry.lean#L17)
* [`Release.same_ray`](../ThreeBody/LineGeometry.lean#L28)
* [`Release.middle_of_largest`](../ThreeBody/LineGeometry.lean#L38)
* [`Release.FirstLine.earlier`](../ThreeBody/FirstLine.lean#L28)
* [`Release.FirstLine.not_triangle`](../ThreeBody/FirstLine.lean#L33)
* [`Release.FirstLine.unique`](../ThreeBody/FirstLine.lean#L36)
* [`Release.Drop.terminal`](../ThreeBody/FirstLine.lean#L62)

### Open sets with a different middle body

* [`Release.flow_family`](../ThreeBody/UniformFlow.lean#L17)
* [`Release.continuous_release`](../ThreeBody/ContinuousRelease.lean#L16)
* [`Release.Strict.strong`](../ThreeBody/OpenSigns.lean#L18)
* [`Release.signs_cont`](../ThreeBody/OpenSigns.lean#L20)
* [`Release.Strict.near`](../ThreeBody/OpenSigns.lean#L41)
* [`Release.Guard.near`](../ThreeBody/OpenSigns.lean#L48)
* [`Release.Drop.strict`](../ThreeBody/TallRelease.lean#L16)
* [`Release.guarded_release`](../ThreeBody/TallRelease.lean#L24)
* [`Release.Guard.short_base`](../ThreeBody/TallRelease.lean#L36)
* [`Release.tall_curvature`](../ThreeBody/TallRelease.lean#L40)
* [`Release.Drop.depart`](../ThreeBody/TallRelease.lean#L46)
* [`Release.tall_neighborhood`](../ThreeBody/TallRelease.lean#L56)
* [`Release.short_near`](../ThreeBody/Nudge.lean#L21)
* [`Release.upset_near`](../ThreeBody/Nudge.lean#L28)
* [`Release.tent_lengths`](../ThreeBody/Nudge.lean#L44)
* [`Release.tall_tent`](../ThreeBody/Nudge.lean#L51)
* [`Release.open_upsets`](../ThreeBody/Nudge.lean#L62)

### Side order through the exact alignment time

* [`Release.area_cycle`](../ThreeBody/LineLabels.lean#L15)
* [`Release.area_flip`](../ThreeBody/LineLabels.lean#L27)
* [`Release.ordinary_cycle`](../ThreeBody/LineLabels.lean#L37)
* [`Release.ordinary_flip`](../ThreeBody/LineLabels.lean#L47)
* [`Release.FirstLine.cycle`](../ThreeBody/LineLabels.lean#L56)
* [`Release.FirstLine.reverse`](../ThreeBody/LineLabels.lean#L69)
* [`Release.flip_sides`](../ThreeBody/LineLabels.lean#L83)
* [`Release.Drop.impulse_increases`](../ThreeBody/LineSpin.lean#L15)
* [`Release.Drop.turned`](../ThreeBody/LineSpin.lean#L29)
* [`Release.FirstLine.still`](../ThreeBody/LineSpin.lean#L34)
* [`Release.FirstLine.rotating`](../ThreeBody/LineSpin.lean#L48)
* [`Release.FirstLine.off_center`](../ThreeBody/LineSpin.lean#L70)
* [`Release.FirstLine.projection_end`](../ThreeBody/LastComparison.lean#L15)
* [`Release.FirstLine.positive_end`](../ThreeBody/LastComparison.lean#L41)
* [`Release.FirstLine.equal_end`](../ThreeBody/LastComparison.lean#L50)
* [`Release.FirstLine.product_end`](../ThreeBody/LastComparison.lean#L54)
* [`Release.FirstLine.order_end`](../ThreeBody/LastComparison.lean#L65)
* [`Release.FirstLine.order_through`](../ThreeBody/LastComparison.lean#L75)
* [`Release.Lands.arrives`](../ThreeBody/EqualFirst.lean#L18)
* [`Release.of_cycle`](../ThreeBody/EqualFirst.lean#L22)
* [`Release.of_flip`](../ThreeBody/EqualFirst.lean#L26)
* [`Release.equal_sorted`](../ThreeBody/EqualFirst.lean#L30)
* [`Release.equal_shortest`](../ThreeBody/EqualFirst.lean#L38)
* [`Release.equal_arrives`](../ThreeBody/EqualFirst.lean#L50)
* [`Release.equal_through`](../ThreeBody/EqualFirst.lean#L76)
* [`Release.SameLongest.cycle`](../ThreeBody/LongestSide.lean#L23)
* [`Release.SameOrder.longest`](../ThreeBody/LongestSide.lean#L31)
* [`Release.KeepsLongest.cycle`](../ThreeBody/LongestSide.lean#L45)
* [`Release.Upset.disproves`](../ThreeBody/LongestSide.lean#L49)
* [`Release.KeepsLongest.constraint`](../ThreeBody/LongestSide.lean#L56)
* [`Release.keeps_longest_iff`](../ThreeBody/LongestSide.lean#L61)
* [`Release.full_order_iff`](../ThreeBody/LongestSide.lean#L83)

### A release with a possibly singular endpoint

* [`Brake.Rest.zero`](../ThreeBody/BrakeArc.lean#L30)
* [`Brake.Rest.radial`](../ThreeBody/BrakeArc.lean#L33)
* [`Brake.Rest.binding`](../ThreeBody/BrakeArc.lean#L35)
* [`Brake.tensor_continuous`](../ThreeBody/BrakeArc.lean#L38)
* [`Brake.Arc.start`](../ThreeBody/BrakeArc.lean#L60)
* [`Brake.Arc.fan`](../ThreeBody/BrakeArc.lean#L62)
* [`Brake.Arc.regular`](../ThreeBody/BrakeArc.lean#L66)
* [`Brake.Arc.radial_form`](../ThreeBody/BrakeArc.lean#L68)
* [`Brake.Arc.hr`](../ThreeBody/BrakeArc.lean#L72)
* [`Brake.Arc.speed`](../ThreeBody/BrakeArc.lean#L82)
* [`Brake.Arc.radial_deriv`](../ThreeBody/BrakeArc.lean#L88)
* [`Brake.Arc.spent_deriv`](../ThreeBody/BrakeArc.lean#L94)
* [`Brake.force_strict`](../ThreeBody/BrakeShrink.lean#L16)
* [`Brake.Arc.fixed_cont`](../ThreeBody/BrakeShrink.lean#L26)
* [`Brake.Arc.nonpos`](../ThreeBody/BrakeShrink.lean#L30)
* [`Brake.Arc.strictly_negative`](../ThreeBody/BrakeShrink.lean#L43)
* [`Brake.Arc.falling`](../ThreeBody/BrakeShrink.lean#L55)
* [`Brake.Arc.moving`](../ThreeBody/BrakeShrink.lean#L59)
* [`Brake.Arc.decreasing`](../ThreeBody/BrakeShrink.lean#L68)
* [`Brake.Arc.spent_mono`](../ThreeBody/BrakeAction.lean#L25)
* [`Brake.Arc.spent_limit`](../ThreeBody/BrakeAction.lean#L29)
* [`Brake.Arc.radial_limit`](../ThreeBody/BrakeAction.lean#L40)
* [`Brake.Arc.chord`](../ThreeBody/BrakeAction.lean#L45)
* [`Brake.Arc.final_chord`](../ThreeBody/BrakeAction.lean#L55)
* [`Brake.Arc.tail_limit`](../ThreeBody/BrakeAction.lean#L66)
* [`Brake.gauge_sq`](../ThreeBody/BrakeGauge.lean#L19)
* [`Brake.gauge_add`](../ThreeBody/BrakeGauge.lean#L22)
* [`Brake.gauge_difference`](../ThreeBody/BrakeGauge.lean#L45)
* [`Brake.Match.symm`](../ThreeBody/BrakeEndpoint.lean#L20)
* [`Brake.Arc.small_change`](../ThreeBody/BrakeEndpoint.lean#L30)
* [`Brake.Arc.end_difference`](../ThreeBody/BrakeEndpoint.lean#L44)

### Energy, duration and a common endpoint

* [`Brake.Arc.loss_nonneg`](../ThreeBody/BrakeComparison.lean#L29)
* [`Brake.Arc.zero_loss`](../ThreeBody/BrakeComparison.lean#L33)
* [`Brake.Arc.difference_cont`](../ThreeBody/BrakeComparison.lean#L43)
* [`Brake.Arc.symmetric_deriv`](../ThreeBody/BrakeComparison.lean#L48)
* [`Brake.Arc.symmetric_mono`](../ThreeBody/BrakeComparison.lean#L60)
* [`Brake.Arc.common_end`](../ThreeBody/BrakeComparison.lean#L72)
* [`Brake.Arc.rigid`](../ThreeBody/BrakeComparison.lean#L81)
* [`Brake.advance`](../ThreeBody/BrakeWait.lean#L21)
* [`Brake.Arc.cut`](../ThreeBody/BrakeWait.lean#L29)
* [`Brake.Arc.wait_deriv`](../ThreeBody/BrakeWait.lean#L41)
* [`Brake.Arc.wait_positive`](../ThreeBody/BrakeWait.lean#L50)
* [`Brake.Arc.energy_lt`](../ThreeBody/BrakeClock.lean#L20)
* [`Brake.Arc.time_eq`](../ThreeBody/BrakeClock.lean#L43)
* [`Brake.Arc.rest_locked`](../ThreeBody/BrakeClock.lean#L55)
* [`Brake.Arc.lengths`](../ThreeBody/BrakeClock.lean#L61)
* [`Brake.Arc.energy_eq`](../ThreeBody/BrakeClock.lean#L73)
* [`Brake.history`](../ThreeBody/BrakeClock.lean#L82)

### Recovering all three distances from the last three

* [`Release.Drop.contact`](../ThreeBody/BrakeContact.lean#L30)
* [`Release.FirstLine.contact`](../ThreeBody/BrakeContact.lean#L36)
* [`Release.Contact.before`](../ThreeBody/BrakeContact.lean#L45)
* [`Release.Contact.column_rest`](../ThreeBody/BrakeContact.lean#L51)
* [`Release.Contact.arc`](../ThreeBody/BrakeContact.lean#L54)
* [`Release.Contact.shrinks`](../ThreeBody/BrakeContact.lean#L69)
* [`Release.Contact.inward`](../ThreeBody/BrakeContact.lean#L74)
* [`Release.SameDistances.symm`](../ThreeBody/BrakeDistances.lean#L22)
* [`Release.SameDistances.gram`](../ThreeBody/BrakeDistances.lean#L25)
* [`Release.SameDistances.matching`](../ThreeBody/BrakeDistances.lean#L32)
* [`Release.measured`](../ThreeBody/BrakeDistances.lean#L41)
* [`Release.distances_of_columns`](../ThreeBody/BrakeDistances.lean#L58)
* [`Release.Contact.initial_energy`](../ThreeBody/BrakeInverse.lean#L20)
* [`Release.Contact.ordinary_energy`](../ThreeBody/BrakeInverse.lean#L26)
* [`Release.Contact.longer`](../ThreeBody/BrakeInverse.lean#L33)
* [`Release.Contact.clock`](../ThreeBody/BrakeInverse.lean#L40)
* [`Release.Contact.compare_time`](../ThreeBody/BrakeInverse.lean#L54)
* [`Release.Contact.same_clock`](../ThreeBody/BrakeInverse.lean#L64)
* [`Release.Contact.inverse`](../ThreeBody/BrakeInverse.lean#L72)
* [`Release.Contact.recover`](../ThreeBody/BrakeInverse.lean#L78)

### Existence and uniqueness of a first contact

* [`Release.subtract_columns`](../ThreeBody/BrakeBound.lean#L16)
* [`Release.Drop.fixed_center`](../ThreeBody/BrakeBound.lean#L21)
* [`Release.Drop.center_difference`](../ThreeBody/BrakeBound.lean#L30)
* [`Release.Contact.spending`](../ThreeBody/BrakeBound.lean#L36)
* [`Release.Contact.displacement`](../ThreeBody/BrakeBound.lean#L54)
* [`Release.Drop.truncate`](../ThreeBody/BrakePrefix.lean#L22)
* [`Release.Drop.agree`](../ThreeBody/BrakePrefix.lean#L27)
* [`Release.Drop.bounded`](../ThreeBody/BrakePrefix.lean#L35)
* [`Release.Drop.le_horizon`](../ThreeBody/BrakePrefix.lean#L49)
* [`Release.OpenDrop.truncate`](../ThreeBody/BrakePrefix.lean#L59)
* [`Release.Drop.full`](../ThreeBody/BrakePrefix.lean#L64)
* [`Release.OpenDrop.position_limit`](../ThreeBody/BrakeLimit.lean#L20)
* [`Release.OpenDrop.close`](../ThreeBody/BrakeLimit.lean#L36)
* [`Release.maximal`](../ThreeBody/BrakeLimit.lean#L57)
* [`Release.Contact.velocity_limit`](../ThreeBody/BrakeContinue.lean#L16)
* [`Release.Contact.truncate`](../ThreeBody/BrakeContinue.lean#L20)
* [`Release.Drop.attach`](../ThreeBody/BrakeContinue.lean#L25)
* [`Release.Contact.more`](../ThreeBody/BrakeContinue.lean#L43)
* [`Release.FirstLine.first`](../ThreeBody/FirstContact.lean#L23)
* [`Release.first_contact`](../ThreeBody/FirstContact.lean#L26)
* [`Release.Contact.agree`](../ThreeBody/FirstContact.lean#L35)
* [`Release.Contact.positions_agree`](../ThreeBody/FirstContact.lean#L41)
* [`Release.FirstContact.latest`](../ThreeBody/FirstContact.lean#L48)
* [`Release.FirstContact.unique`](../ThreeBody/FirstContact.lean#L56)
* [`Release.FirstContact.time_eq`](../ThreeBody/FirstContact.lean#L62)
* [`Release.FirstContact.recover`](../ThreeBody/FirstContact.lean#L68)

### The map from releases to first lineups

* [`Release.place_left`](../ThreeBody/ReleasePlacement.lean#L22)
* [`Release.place_right`](../ThreeBody/ReleasePlacement.lean#L25)
* [`Release.place_distances`](../ThreeBody/ReleasePlacement.lean#L28)
* [`Release.place_rank`](../ThreeBody/ReleasePlacement.lean#L33)
* [`Release.SameDistances.rotation`](../ThreeBody/ReleasePlacement.lean#L39)
* [`Release.SameDistances.placement`](../ThreeBody/ReleasePlacement.lean#L58)
* [`Release.place_accel`](../ThreeBody/ReleaseCongruence.lean#L18)
* [`Release.place_deriv`](../ThreeBody/ReleaseCongruence.lean#L24)
* [`Release.place_motion`](../ThreeBody/ReleaseCongruence.lean#L30)
* [`Release.Contact.place`](../ThreeBody/ReleaseCongruence.lean#L35)
* [`Release.FirstContact.place`](../ThreeBody/ReleaseCongruence.lean#L47)
* [`Release.Contact.congruent`](../ThreeBody/ReleaseCongruence.lean#L53)
* [`Release.FirstContact.determined`](../ThreeBody/ReleaseCongruence.lean#L62)
* [`Release.Contact.rigid_inverse`](../ThreeBody/ReleaseCongruence.lean#L70)
* [`Release.distances_eq`](../ThreeBody/BrakeMap.lean#L22)
* [`Release.line_distances`](../ThreeBody/BrakeMap.lean#L28)
* [`Release.Realizes.unique`](../ThreeBody/BrakeMap.lean#L53)
* [`Release.Realizes.injective`](../ThreeBody/BrakeMap.lean#L58)
* [`Release.map_exists`](../ThreeBody/BrakeMap.lean#L67)
* [`Release.firstMap_spec`](../ThreeBody/BrakeMap.lean#L74)
* [`Release.firstMap_iff`](../ThreeBody/BrakeMap.lean#L77)
* [`Release.firstMap_line`](../ThreeBody/BrakeMap.lean#L83)
* [`Release.firstMap_injective`](../ThreeBody/BrakeMap.lean#L88)

### Total collision and the final rate of shrinkage

* [`Release.tangentStart_eq`](../ThreeBody/BrakeStart.lean#L23)
* [`Release.start_deriv`](../ThreeBody/BrakeStart.lean#L26)
* [`Release.tangent_deriv`](../ThreeBody/BrakeStart.lean#L51)
* [`Release.from_right`](../ThreeBody/BrakeStart.lean#L64)
* [`Release.distances_zero`](../ThreeBody/BrakeTriple.lean#L20)
* [`Release.coincident_line`](../ThreeBody/BrakeTriple.lean#L26)
* [`Release.Contact.triple`](../ThreeBody/BrakeTriple.lean#L31)
* [`Release.first_of_total`](../ThreeBody/BrakeTriple.lean#L38)
* [`Release.FirstContact.total_iff`](../ThreeBody/BrakeTriple.lean#L45)
* [`Release.firstMap_origin`](../ThreeBody/BrakeTriple.lean#L57)
* [`Brake.force_separated`](../ThreeBody/LastInertia.lean#L17)
* [`Brake.Arc.fixed_end`](../ThreeBody/LastInertia.lean#L29)
* [`Brake.Arc.end_negative`](../ThreeBody/LastInertia.lean#L46)
* [`Brake.Arc.end_deriv`](../ThreeBody/LastInertia.lean#L62)
* [`Release.surviving_pair`](../ThreeBody/BrakeSize.lean#L17)
* [`Release.Contact.last_size`](../ThreeBody/BrakeSize.lean#L25)
* [`Release.Contact.last_negative`](../ThreeBody/BrakeSize.lean#L47)
* [`Release.FirstLine.inward_end`](../ThreeBody/BrakeSize.lean#L52)

### Stability over a finite noncollinear segment

* [`Release.flow_tube`](../ThreeBody/FlowTube.lean#L17)
* [`Release.FlowPiece.prefix`](../ThreeBody/FlowSegment.lean#L23)
* [`Release.FlowPiece.link`](../ThreeBody/FlowSegment.lean#L26)
* [`Release.FlowPiece.same`](../ThreeBody/FlowSegment.lean#L37)
* [`Release.Tracked.advance`](../ThreeBody/FlowSegment.lean#L42)
* [`Release.FlowPiece.tracked`](../ThreeBody/Tracked.lean#L16)
* [`Release.phase_near`](../ThreeBody/ReleaseTracking.lean#L17)
* [`Release.tracking`](../ThreeBody/ReleaseTracking.lean#L20)
* [`Release.Drop.track`](../ThreeBody/ReleaseTracking.lean#L25)

### Time and position at first contact, including collisions

* [`Release.sheet_cont`](../ThreeBody/LineWarning.lean#L18)
* [`Release.line_sheet`](../ThreeBody/LineWarning.lean#L23)
* [`Release.sheet_deriv`](../ThreeBody/LineWarning.lean#L27)
* [`Release.warning`](../ThreeBody/LineWarning.lean#L33)
* [`Release.Contact.segment`](../ThreeBody/ReleaseWarning.lean#L19)
* [`Release.urgency_near`](../ThreeBody/ReleaseWarning.lean#L29)
* [`Release.Expires.short`](../ThreeBody/ReleaseWarning.lean#L48)
* [`Release.short_end`](../ThreeBody/ReleaseWarning.lean#L56)
* [`Release.Drop.short`](../ThreeBody/ReleaseTime.lean#L18)
* [`Release.FirstContact.clock_continuous`](../ThreeBody/ReleaseTime.lean#L27)
* [`Release.horizon_continuous`](../ThreeBody/ReleaseTime.lean#L46)
* [`Release.Contact.to_end`](../ThreeBody/ReleaseEnd.lean#L17)
* [`Release.Contact.end_lt`](../ThreeBody/ReleaseEnd.lean#L26)
* [`Release.binding_at`](../ThreeBody/ReleaseEnd.lean#L31)
* [`Release.end_exists`](../ThreeBody/ReleaseEnd.lean#L44)
* [`Release.landing_spec`](../ThreeBody/ReleaseEnd.lean#L52)
* [`Release.FirstContact.end_eq`](../ThreeBody/ReleaseEnd.lean#L56)
* [`Release.short_tail`](../ThreeBody/Landing.lean#L16)
* [`Release.FirstContact.landing_limit`](../ThreeBody/Landing.lean#L26)
* [`Release.landing_continuous`](../ThreeBody/Landing.lean#L53)

### Continuity in the three labeled distances

* [`Release.axes_of_triangle`](../ThreeBody/DistanceFrame.lean#L24)
* [`Release.along_actual`](../ThreeBody/DistanceFrame.lean#L34)
* [`Release.across_sq`](../ThreeBody/DistanceFrame.lean#L39)
* [`Release.Axes.continuous`](../ThreeBody/DistanceFrame.lean#L55)
* [`Release.Axes.actual`](../ThreeBody/DistanceFrame.lean#L63)
* [`Release.distances_cont`](../ThreeBody/FirstContinuity.lean#L18)
* [`Release.SameDistances.binding`](../ThreeBody/FirstContinuity.lean#L23)
* [`Release.SameDistances.rank`](../ThreeBody/FirstContinuity.lean#L29)
* [`Release.val_cont`](../ThreeBody/FirstContinuity.lean#L38)
* [`Release.firstMap_of`](../ThreeBody/FirstContinuity.lean#L43)
* [`Release.firstMap_frame`](../ThreeBody/FirstContinuity.lean#L51)
* [`Release.firstMap_continuous`](../ThreeBody/FirstContinuity.lean#L58)

### An energy clock for a release from rest

* [`Brake.angle_rate`](../ThreeBody/BrakeAngle.lean#L18)
* [`Brake.angle_time`](../ThreeBody/BrakeAngle.lean#L30)
* [`Brake.norm_control`](../ThreeBody/BrakeTimer.lean#L16)
* [`Brake.Arc.trial_strict`](../ThreeBody/BrakeTimer.lean#L28)
* [`Brake.Arc.trial_time`](../ThreeBody/BrakeTimer.lean#L35)
* [`Brake.resize`](../ThreeBody/BrakeTrial.lean#L17)
* [`Brake.trial_normalize`](../ThreeBody/BrakeTrial.lean#L30)
* [`Release.timeBound_pos`](../ThreeBody/ReleaseTimer.lean#L22)
* [`Release.timeBound_ref`](../ThreeBody/ReleaseTimer.lean#L27)
* [`Release.timer_finish`](../ThreeBody/ReleaseTimer.lean#L36)
* [`Release.Contact.time_lt`](../ThreeBody/ReleaseTimer.lean#L41)
* [`Release.first_time_lt`](../ThreeBody/ReleaseTimer.lean#L55)

### The energy bound with arbitrary starting velocities at zero angular momentum

* [`Brake.weak_rate`](../ThreeBody/FreeAngle.lean#L16)
* [`Brake.free_angle`](../ThreeBody/FreeAngle.lean#L28)
* [`Brake.free_trial`](../ThreeBody/FreeTrial.lean#L17)
* [`Release.Contact.stretch`](../ThreeBody/FreeMotion.lean#L29)
* [`Release.Stretch.start`](../ThreeBody/FreeMotion.lean#L36)
* [`Release.Stretch.earlier`](../ThreeBody/FreeMotion.lean#L39)
* [`Release.Stretch.columns`](../ThreeBody/FreeMotion.lean#L42)
* [`Release.Stretch.angular`](../ThreeBody/FreeMotion.lean#L54)
* [`Release.Stretch.energy`](../ThreeBody/FreeMotion.lean#L63)
* [`Release.Stretch.segment`](../ThreeBody/FreeMotion.lean#L82)
* [`Release.Stretch.fan`](../ThreeBody/FreeMotion.lean#L88)
* [`Release.span_double`](../ThreeBody/FreeTimer.lean#L20)
* [`Release.span_finish`](../ThreeBody/FreeTimer.lean#L24)
* [`Release.trial_pair`](../ThreeBody/FreeTimer.lean#L29)
* [`Release.Stretch.potential_lower`](../ThreeBody/FreeTimer.lean#L41)
* [`Release.Stretch.initial_angle`](../ThreeBody/FreeTimer.lean#L51)
* [`Release.Stretch.span_lt`](../ThreeBody/FreeTimer.lean#L62)
* [`Release.line_by_energy`](../ThreeBody/LineByEnergy.lean#L20)
* [`Release.line_by_previous_bound`](../ThreeBody/LineByEnergy.lean#L33)
* [`Release.first_contact_by_energy`](../ThreeBody/LineByEnergy.lean#L44)

### Exact and limiting comparison with the time estimate in arXiv:2211.02512

* [`Release.TimeFactors.scale_pos`](../ThreeBody/TimeFactors.lean#L21)
* [`Release.TimeFactors.scale_eq`](../ThreeBody/TimeFactors.lean#L25)
* [`Release.TimeFactors.across`](../ThreeBody/TimeFactors.lean#L31)
* [`Release.TimeFactors.helper`](../ThreeBody/TimeFactors.lean#L36)
* [`Release.TimeFactors.term_eq`](../ThreeBody/TimeFactors.lean#L41)
* [`Release.TimeFactors.norm_eq`](../ThreeBody/TimeFactors.lean#L46)
* [`Release.TimeFactors.factor_eq`](../ThreeBody/TimeFactors.lean#L55)
* [`Release.TimeFactors.ratio`](../ThreeBody/TimeFactors.lean#L62)
* [`Release.TimeFactors.nonstrict`](../ThreeBody/TimeFactors.lean#L66)
* [`Release.TimeFactors.only_equal`](../ThreeBody/TimeFactors.lean#L74)
* [`Release.TimeFactors.same_weight`](../ThreeBody/TimeFactors.lean#L86)
* [`Release.TimeFactors.sharp`](../ThreeBody/TimeFactors.lean#L91)
* [`Release.span_le`](../ThreeBody/TimeComparison.lean#L18)
* [`Release.span_eq_iff`](../ThreeBody/TimeComparison.lean#L22)
* [`Release.span_strict_iff`](../ThreeBody/TimeComparison.lean#L27)
* [`Release.drop_half`](../ThreeBody/TimeComparison.lean#L31)
* [`Release.LightThird.coefficient`](../ThreeBody/TimeExample.lean#L20)
* [`Release.LightThird.former`](../ThreeBody/TimeExample.lean#L23)
* [`Release.LightThird.time`](../ThreeBody/TimeExample.lean#L34)
* [`Release.LightThird.previous`](../ThreeBody/TimeExample.lean#L50)
* [`Release.LightThird.reduction`](../ThreeBody/TimeExample.lean#L64)
* [`Release.TimeFactors.term_strict`](../ThreeBody/FactorRange.lean#L16)
* [`Release.TimeFactors.range`](../ThreeBody/FactorRange.lean#L24)
* [`Release.span_range`](../ThreeBody/FactorRange.lean#L45)
* [`Release.TimeFactors.k_small`](../ThreeBody/FactorLimit.lean#L22)
* [`Release.TimeFactors.limit_ratio`](../ThreeBody/FactorLimit.lean#L32)
* [`Release.TimeFactors.near_limit`](../ThreeBody/FactorLimit.lean#L44)

### Expansion, accumulated kinetic energy and displacement from the starting state

* [`Brake.ceiling_nonneg`](../ThreeBody/RateCeiling.lean#L18)
* [`Brake.rate_ceiling`](../ThreeBody/RateCeiling.lean#L20)
* [`Brake.barrier_initial`](../ThreeBody/RateCeiling.lean#L37)
* [`Brake.shifted`](../ThreeBody/RateCeiling.lean#L45)
* [`Brake.RegularPart.start`](../ThreeBody/SizeCeiling.lean#L26)
* [`Brake.RegularPart.fan`](../ThreeBody/SizeCeiling.lean#L28)
* [`Brake.RegularPart.radial_form`](../ThreeBody/SizeCeiling.lean#L32)
* [`Brake.RegularPart.rate`](../ThreeBody/SizeCeiling.lean#L39)
* [`Brake.RegularPart.size`](../ThreeBody/SizeCeiling.lean#L43)
* [`Brake.RegularPart.radial_bound`](../ThreeBody/SizeCeiling.lean#L68)
* [`Brake.RegularPart.energy`](../ThreeBody/KineticCeiling.lean#L22)
* [`Brake.RegularPart.spent_deriv`](../ThreeBody/KineticCeiling.lean#L32)
* [`Brake.RegularPart.chord`](../ThreeBody/KineticCeiling.lean#L38)
* [`Brake.RegularPart.spent_lower`](../ThreeBody/KineticCeiling.lean#L49)
* [`Brake.RegularPart.spent_bound`](../ThreeBody/KineticCeiling.lean#L59)
* [`Release.center_sub`](../ThreeBody/DriftingCenter.lean#L16)
* [`Release.speed_with_center`](../ThreeBody/DriftingCenter.lean#L20)
* [`Release.Stretch.center_rate`](../ThreeBody/DriftingCenter.lean#L43)
* [`Release.Stretch.center_line`](../ThreeBody/DriftingCenter.lean#L52)
* [`Release.Stretch.center_between`](../ThreeBody/DriftingCenter.lean#L65)
* [`Release.cap_pos`](../ThreeBody/FlightAllowance.lean#L27)
* [`Release.cap_gt`](../ThreeBody/FlightAllowance.lean#L30)
* [`Release.Stretch.regularPart`](../ThreeBody/FlightAllowance.lean#L37)
* [`Release.Stretch.expansion`](../ThreeBody/FlightAllowance.lean#L44)
* [`Release.Stretch.kinetic`](../ThreeBody/FlightAllowance.lean#L49)
* [`Release.Stretch.displacement`](../ThreeBody/FlightAllowance.lean#L59)

### Construction and uniqueness up to the first lineup

* [`Release.piece_same`](../ThreeBody/TravelPiece.lean#L28)
* [`Release.to_piece`](../ThreeBody/TravelPiece.lean#L33)
* [`Release.to_stretch`](../ThreeBody/TravelPiece.lean#L37)
* [`Release.longer_piece`](../ThreeBody/TravelPiece.lean#L43)
* [`Release.Stretch.duration`](../ThreeBody/TravelPiece.lean#L49)
* [`Release.Stretch.less`](../ThreeBody/TravelPiece.lean#L52)
* [`Release.Stretch.same`](../ThreeBody/TravelPiece.lean#L60)
* [`Release.durations_ne`](../ThreeBody/TravelPiece.lean#L65)
* [`Release.durations_longer`](../ThreeBody/TravelPiece.lean#L70)
* [`Release.join_all`](../ThreeBody/TravelUnion.lean#L21)
* [`Release.Maximal.stretch`](../ThreeBody/TravelUnion.lean#L56)
* [`Release.Maximal.global`](../ThreeBody/TravelUnion.lean#L66)
* [`Release.Arrival.straight_displacement`](../ThreeBody/TravelLimit.lean#L26)
* [`Release.Stretch.position_limit`](../ThreeBody/TravelLimit.lean#L40)
* [`Release.Stretch.close`](../ThreeBody/TravelLimit.lean#L52)
* [`Release.bounded_velocity_limit`](../ThreeBody/FiniteVelocity.lean#L16)
* [`Release.Arrival.agree`](../ThreeBody/TravelContact.lean#L19)
* [`Release.Alignment.latest`](../ThreeBody/TravelContact.lean#L26)
* [`Release.Alignment.unique`](../ThreeBody/TravelContact.lean#L36)
* [`Release.Alignment.bounded`](../ThreeBody/TravelContact.lean#L43)
* [`Release.Alignment.end_time`](../ThreeBody/TravelContact.lean#L48)
* [`Release.Arrival.longer`](../ThreeBody/TravelContact.lean#L56)
* [`Release.first_alignment`](../ThreeBody/TravelContact.lean#L67)
* [`Release.negative_bounded`](../ThreeBody/InitialLineup.lean#L19)
* [`Release.lineup_from_data`](../ThreeBody/InitialLineup.lean#L28)
* [`Release.lineup_before_limit`](../ThreeBody/InitialLineup.lean#L41)

### All energies, infinite motion and finite signs of an approaching lineup

* [`Release.HitsLine.bounded`](../ThreeBody/GlobalEscape.lean#L25)
* [`Release.Forever.unbounded`](../ThreeBody/GlobalEscape.lean#L29)
* [`Release.Forever.nonnegative`](../ThreeBody/GlobalEscape.lean#L37)
* [`Release.Forever.unique`](../ThreeBody/GlobalEscape.lean#L42)
* [`Release.hits_iff`](../ThreeBody/GlobalEscape.lean#L52)
* [`Release.forever_iff`](../ThreeBody/GlobalEscape.lean#L58)
* [`Release.dichotomy`](../ThreeBody/GlobalEscape.lean#L64)
* [`Release.infinite_positive`](../ThreeBody/LineSignal.lean#L20)
* [`Release.Forever.positive`](../ThreeBody/LineSignal.lean#L36)
* [`Release.HitsLine.signal`](../ThreeBody/LineSignal.lean#L44)
* [`Release.alignment_if_nonpositive`](../ThreeBody/LineSignal.lean#L52)
* [`Release.alignment_iff_signal`](../ThreeBody/LineSignal.lean#L59)
* [`Release.Alignment.prefix_lt`](../ThreeBody/SignalWindow.lean#L18)
* [`Release.HitsLine.endpoints`](../ThreeBody/SignalWindow.lean#L29)
* [`Release.HitsLine.later`](../ThreeBody/SignalWindow.lean#L34)
* [`Release.Alignment.short`](../ThreeBody/SignalWindow.lean#L39)
* [`Release.signal_window`](../ThreeBody/SignalWindow.lean#L46)

### Stability of the first alignment time and the terminal positions

* [`Release.HitsLine.window_near`](../ThreeBody/ImpactTime.lean#L20)
* [`Release.HitsLine.near`](../ThreeBody/ImpactTime.lean#L33)
* [`Release.HitsLine.time_continuous`](../ThreeBody/ImpactTime.lean#L38)
* [`Release.Forever.near`](../ThreeBody/ImpactTime.lean#L47)
* [`Release.ceiling_at`](../ThreeBody/ContinuousAllowance.lean#L19)
* [`Release.allowance_at`](../ThreeBody/ContinuousAllowance.lean#L33)
* [`Release.Arrival.end_close`](../ThreeBody/ContinuousAllowance.lean#L44)
* [`Release.HitsLine.impact_spec`](../ThreeBody/ImpactPositions.lean#L22)
* [`Release.Alignment.impact_eq`](../ThreeBody/ImpactPositions.lean#L27)
* [`Release.HitsLine.impact_line`](../ThreeBody/ImpactPositions.lean#L33)
* [`Release.HitsLine.distance`](../ThreeBody/ImpactPositions.lean#L38)
* [`Release.signal_positions`](../ThreeBody/ImpactPositions.lean#L51)
* [`Release.close_tail`](../ThreeBody/ImpactContinuity.lean#L18)
* [`Release.HitsLine.impact_continuous`](../ThreeBody/ImpactContinuity.lean#L26)
* [`Release.HitsLine.time_pos`](../ThreeBody/InfiniteTime.lean#L23)
* [`Release.HitsLine.clock_pos`](../ThreeBody/InfiniteTime.lean#L27)
* [`Release.Forever.clock_zero`](../ThreeBody/InfiniteTime.lean#L31)
* [`Release.clock_zero_iff`](../ThreeBody/InfiniteTime.lean#L36)
* [`Release.clock_continuous`](../ThreeBody/InfiniteTime.lean#L43)

### An expanding unequal-mass triangle with a known middle body and time interval

* [`Release.Growing.geometry`](../ThreeBody/GrowingExample.lean#L27)
* [`Release.Growing.still`](../ThreeBody/GrowingExample.lean#L35)
* [`Release.Growing.rates`](../ThreeBody/GrowingExample.lean#L42)
* [`Release.Growing.energy`](../ThreeBody/GrowingExample.lean#L48)
* [`Release.Growing.positive_energy`](../ThreeBody/GrowingExample.lean#L62)
* [`Release.Growing.balance_pos`](../ThreeBody/GrowingExample.lean#L66)
* [`Release.Growing.zero_energy`](../ThreeBody/GrowingExample.lean#L68)
* [`Release.negative_rate`](../ThreeBody/GrowingLineup.lean#L19)
* [`Release.Growing.before_one`](../ThreeBody/GrowingLineup.lean#L37)
* [`Release.Growing.sides`](../ThreeBody/GrowingLineup.lean#L44)
* [`Release.Growing.area`](../ThreeBody/GrowingLineup.lean#L59)
* [`Release.coast_deriv`](../ThreeBody/CoastTube.lean#L19)
* [`Release.Arrival.coast_bound`](../ThreeBody/CoastTube.lean#L24)
* [`Release.Arrival.coast_tube`](../ThreeBody/CoastTube.lean#L46)
* [`Release.Growing.moving_apart`](../ThreeBody/GrowingTube.lean#L23)
* [`Release.Growing.lower`](../ThreeBody/GrowingTube.lean#L29)
* [`Release.Growing.clear`](../ThreeBody/GrowingTube.lean#L46)
* [`Release.Growing.force_bound`](../ThreeBody/GrowingTube.lean#L58)
* [`Release.Growing.little_pull`](../ThreeBody/GrowingTube.lean#L65)
* [`Release.Growing.close`](../ThreeBody/GrowingTube.lean#L75)
* [`Release.Growing.order_on_line`](../ThreeBody/GrowingOrder.lean#L23)
* [`Release.Growing.heights`](../ThreeBody/GrowingOrder.lean#L43)
* [`Release.Growing.coordinates`](../ThreeBody/GrowingOrder.lean#L52)
* [`Release.Growing.order_time`](../ThreeBody/GrowingOrder.lean#L58)
* [`Release.Growing.dot_stays_positive`](../ThreeBody/GrowingVelocity.lean#L19)
* [`Release.Growing.increasing`](../ThreeBody/GrowingVelocity.lean#L36)
* [`Release.Growing.velocity`](../ThreeBody/GrowingVelocity.lean#L49)
* [`Release.Growing.side_increases`](../ThreeBody/GrowingMotion.lean#L20)
* [`Release.Growing.expands`](../ThreeBody/GrowingMotion.lean#L42)
* [`Release.Growing.example_from_data`](../ThreeBody/GrowingMotion.lean#L66)

### A planar proof of invariance of domain

* [`PlaneMap.negative_circle`](../ThreeBody/CircleTest.lean#L17)
* [`PlaneMap.equal_phase`](../ThreeBody/CircleTest.lean#L21)
* [`PlaneMap.odd_zero`](../ThreeBody/CircleTest.lean#L34)
* [`PlaneMap.weight_range`](../ThreeBody/PlaneGap.lean#L15)
* [`PlaneMap.weight_small`](../ThreeBody/PlaneGap.lean#L18)
* [`PlaneMap.weight_circle`](../ThreeBody/PlaneGap.lean#L21)
* [`PlaneMap.gap_cont`](../ThreeBody/PlaneGap.lean#L28)
* [`PlaneMap.gap_ne`](../ThreeBody/PlaneGap.lean#L32)
* [`PlaneMap.separation`](../ThreeBody/PlaneGap.lean#L42)
* [`PlaneMap.test_zero`](../ThreeBody/PlaneOpen.lean#L18)
* [`PlaneMap.local_surjection`](../ThreeBody/PlaneOpen.lean#L31)
* [`PlaneMap.plane_open`](../ThreeBody/PlaneOpen.lean#L49)
* [`PlaneMap.plane_embedding`](../ThreeBody/PlaneOpen.lean#L57)

### Coordinates on the fixed energy surface and on the collinear target

* [`Release.across_strict`](../ThreeBody/BrakeCoordinates.lean#L17)
* [`Release.Axes.model_gaps`](../ThreeBody/BrakeCoordinates.lean#L30)
* [`Release.Axes.arm_size`](../ThreeBody/BrakeCoordinates.lean#L34)
* [`Release.Axes.arm_dot`](../ThreeBody/BrakeCoordinates.lean#L40)
* [`Release.Axes.model_triangle`](../ThreeBody/BrakeCoordinates.lean#L43)
* [`Release.Axes.model_base`](../ThreeBody/BrakeCoordinates.lean#L49)
* [`Release.Axes.model_along`](../ThreeBody/BrakeCoordinates.lean#L52)
* [`Release.Axes.model_across`](../ThreeBody/BrakeCoordinates.lean#L57)
* [`Release.Axes.model_surj`](../ThreeBody/BrakeCoordinates.lean#L63)
* [`Release.Axes.model_binding`](../ThreeBody/BrakeChart.lean#L19)
* [`Release.Axes.size_pos`](../ThreeBody/BrakeChart.lean#L27)
* [`Release.Axes.at_energy`](../ThreeBody/BrakeChart.lean#L30)
* [`Release.Axes.chart_onto`](../ThreeBody/BrakeChart.lean#L40)
* [`Release.Axes.chart_injective`](../ThreeBody/BrakeChart.lean#L52)
* [`Release.Axes.chart_continuous`](../ThreeBody/BrakeChart.lean#L66)
* [`Release.line_mem`](../ThreeBody/LineCoordinates.lean#L19)
* [`Release.code_cont`](../ThreeBody/LineCoordinates.lean#L24)
* [`Release.decode_cont`](../ThreeBody/LineCoordinates.lean#L31)
* [`Release.offset_eq`](../ThreeBody/LineCoordinates.lean#L35)
* [`Release.decode_mem`](../ThreeBody/LineCoordinates.lean#L42)
* [`Release.decode_code`](../ThreeBody/LineCoordinates.lean#L54)
* [`Release.code_decode`](../ThreeBody/LineCoordinates.lean#L64)

### The open disk, continuous inverse and a neighborhood of triple collision

* [`Release.lineMap_continuous`](../ThreeBody/BrakeOpen.lean#L27)
* [`Release.lineMap_injective`](../ThreeBody/BrakeOpen.lean#L31)
* [`Release.encoded_open`](../ThreeBody/BrakeOpen.lean#L35)
* [`Release.lineMap_open`](../ThreeBody/BrakeOpen.lean#L41)
* [`Release.open_embedding`](../ThreeBody/BrakeOpen.lean#L54)
* [`Release.first_embedding`](../ThreeBody/BrakeOpen.lean#L59)
* [`Release.inverse_continuous`](../ThreeBody/BrakeOpen.lean#L63)
* [`Release.chart_arrival`](../ThreeBody/BrakeDisk.lean#L26)
* [`Release.image_disk`](../ThreeBody/BrakeDisk.lean#L41)
* [`Release.nearby_unique`](../ThreeBody/BrakeDisk.lean#L46)
* [`Release.Axes.model_equi`](../ThreeBody/BrakeOrigin.lean#L23)
* [`Release.origin_hit`](../ThreeBody/BrakeOrigin.lean#L43)
* [`Release.nearby_origin`](../ThreeBody/BrakeOrigin.lean#L51)
* [`Release.small_binary`](../ThreeBody/BrakeOrigin.lean#L60)

### Clearance on any interval strictly before a first lineup from rest

* [`Release.difference_form`](../ThreeBody/RemainingSpeed.lean#L16)
* [`Release.speed_by_form`](../ThreeBody/RemainingSpeed.lean#L24)
* [`Release.Contact.remaining_speed`](../ThreeBody/RemainingSpeed.lean#L40)
* [`Release.SeparatedBy.mono`](../ThreeBody/RemainingGap.lean#L21)
* [`Release.gapBound_pos`](../ThreeBody/RemainingGap.lean#L27)
* [`Release.gaps_by_binding`](../ThreeBody/RemainingGap.lean#L35)
* [`Release.diameter_size`](../ThreeBody/RemainingGap.lean#L53)
* [`Release.earlyGap_pos`](../ThreeBody/RemainingGap.lean#L69)
* [`Release.Contact.separated`](../ThreeBody/RemainingGap.lean#L74)
* [`Release.distance_bounds`](../ThreeBody/RemainingDistance.lean#L18)
* [`Release.lengths_lipschitz`](../ThreeBody/RemainingDistance.lean#L23)
* [`Release.lengthCost_pos`](../ThreeBody/RemainingDistance.lean#L40)
* [`Release.Contact.final_lengths`](../ThreeBody/RemainingDistance.lean#L43)
* [`Release.diameterCap_pos`](../ThreeBody/RemainingDistance.lean#L58)
* [`Release.Contact.all_lengths`](../ThreeBody/RemainingDistance.lean#L61)

### A positive lower bound on the starting area for bounded binary targets

* [`Release.Binary.Band.width_pos`](../ThreeBody/BinaryBand.lean#L35)
* [`Release.Binary.Band.cost_pos`](../ThreeBody/BinaryBand.lean#L36)
* [`Release.Binary.Band.start_pos`](../ThreeBody/BinaryBand.lean#L37)
* [`Release.Binary.Band.delay_pos`](../ThreeBody/BinaryBand.lean#L38)
* [`Release.Binary.Band.buffer_pos`](../ThreeBody/BinaryBand.lean#L40)
* [`Release.Binary.Band.margin_pos`](../ThreeBody/BinaryBand.lean#L41)
* [`Release.Binary.Band.delay_start`](../ThreeBody/BinaryBand.lean#L42)
* [`Release.Binary.Band.delay_far`](../ThreeBody/BinaryBand.lean#L45)
* [`Release.Binary.EndPair.end_norm`](../ThreeBody/BinaryBand.lean#L59)
* [`Release.Binary.EndPair.diameter`](../ThreeBody/BinaryBand.lean#L65)
* [`Release.Binary.EndPair.length_bound`](../ThreeBody/BinaryBand.lean#L68)
* [`Release.Binary.EndPair.duration`](../ThreeBody/BinaryBand.lean#L72)
* [`Release.Binary.EndPair.safe`](../ThreeBody/BinaryBand.lean#L82)
* [`Release.Binary.EndPair.outer`](../ThreeBody/BinaryBand.lean#L86)
* [`Release.Binary.EndPair.initial_part`](../ThreeBody/BinaryBand.lean#L102)
* [`Release.Binary.area_eq_lengths`](../ThreeBody/FlatBand.lean#L19)
* [`Release.Binary.area_cont`](../ThreeBody/FlatBand.lean#L24)
* [`Release.Binary.mass_area`](../ThreeBody/FlatBand.lean#L26)
* [`Release.Binary.area_decreases`](../ThreeBody/FlatBand.lean#L31)
* [`Release.Binary.flat_at`](../ThreeBody/FlatBand.lean#L43)
* [`Release.Binary.tie_area`](../ThreeBody/FlatBand.lean#L51)
* [`Release.Binary.no_tie`](../ThreeBody/FlatBand.lean#L64)
* [`Release.Binary.squared_gap`](../ThreeBody/FlatForce.lean#L15)
* [`Release.Binary.inverse_gap`](../ThreeBody/FlatForce.lean#L32)
* [`Release.Binary.factor_pos`](../ThreeBody/FlatForce.lean#L53)
* [`Release.Binary.floorForce_pos`](../ThreeBody/FlatForce.lean#L56)
* [`Release.Binary.large_force`](../ThreeBody/FlatForce.lean#L60)
* [`Release.Binary.small_force`](../ThreeBody/FlatForce.lean#L76)
* [`Release.Binary.constant_sign`](../ThreeBody/SignedTorque.lean#L15)
* [`Release.Binary.increase_on`](../ThreeBody/SignedTorque.lean#L37)
* [`Release.Binary.imbalance`](../ThreeBody/SignedTorque.lean#L51)
* [`Release.Binary.EndPair.inner_limit`](../ThreeBody/BinaryImpulse.lean#L20)
* [`Release.Binary.EndPair.impulse_limit`](../ThreeBody/BinaryImpulse.lean#L27)
* [`Release.Binary.EndPair.force_continuous`](../ThreeBody/BinaryImpulse.lean#L48)
* [`Release.Binary.EndPair.imbalance_impossible`](../ThreeBody/BinaryImpulse.lean#L58)
* [`Release.Binary.Band.high_pos`](../ThreeBody/BinaryThickness.lean#L24)
* [`Release.Binary.Band.low_pos`](../ThreeBody/BinaryThickness.lean#L25)
* [`Release.Binary.Band.last_pos`](../ThreeBody/BinaryThickness.lean#L26)
* [`Release.Binary.Band.small_pos`](../ThreeBody/BinaryThickness.lean#L28)
* [`Release.Binary.Band.threshold_pos`](../ThreeBody/BinaryThickness.lean#L29)
* [`Release.Binary.Band.too_short`](../ThreeBody/BinaryThickness.lean#L31)
* [`Release.Binary.Band.small_le`](../ThreeBody/BinaryThickness.lean#L36)
* [`Release.Binary.EndPair.thickness`](../ThreeBody/BinaryThickness.lean#L43)

### Every binary first lineup and every choice of the colliding pair

* [`Release.Binary.pool_compact`](../ThreeBody/BinaryCompact.lean#L22)
* [`Release.Binary.pool_triangle`](../ThreeBody/BinaryCompact.lean#L26)
* [`Release.Binary.norm_at_zero`](../ThreeBody/BinaryCompact.lean#L32)
* [`Release.Binary.records_compact`](../ThreeBody/BinaryCompact.lean#L42)
* [`Release.Binary.records_reachable`](../ThreeBody/BinaryCompact.lean#L53)
* [`Release.Binary.reachable_record`](../ThreeBody/BinaryCompact.lean#L62)
* [`Release.Binary.achieved_closed`](../ThreeBody/BinaryRay.lean#L21)
* [`Release.Binary.achieved_open`](../ThreeBody/BinaryRay.lean#L33)
* [`Release.Binary.propagate`](../ThreeBody/BinaryRay.lean#L42)
* [`Release.Binary.pair23`](../ThreeBody/BinaryRay.lean#L50)
* [`Release.Binary.cycle_distances`](../ThreeBody/AllBinary.lean#L18)
* [`Release.Binary.cycle_binding`](../ThreeBody/AllBinary.lean#L23)
* [`Release.Binary.cycle_contact`](../ThreeBody/AllBinary.lean#L28)
* [`Release.Binary.Reachable.cycle`](../ThreeBody/AllBinary.lean#L43)
* [`Release.Binary.Reachable.unique`](../ThreeBody/AllBinary.lean#L55)
* [`Release.Binary.all_binary`](../ThreeBody/AllBinary.lean#L62)

### The transverse motion and the earliest possible lineup

* [`Release.perpendicular`](../ThreeBody/ProjectLine.lean#L18)
* [`Release.project_in_triangle`](../ThreeBody/ProjectLine.lean#L34)
* [`Release.gap_projection`](../ThreeBody/ProjectLine.lean#L55)
* [`Release.rateCap_pos`](../ThreeBody/ProjectForce.lean#L20)
* [`Release.project_force`](../ThreeBody/ProjectForce.lean#L26)
* [`Release.traversal`](../ThreeBody/TransverseTime.lean#L18)
* [`Release.Contact.transverse`](../ThreeBody/TransverseTime.lean#L59)
* [`Release.SeparatedBy.move`](../ThreeBody/NearStart.lean#L19)
* [`Release.force_size`](../ThreeBody/NearStart.lean#L25)
* [`Release.gravity_ceiling`](../ThreeBody/NearStart.lean#L32)
* [`Release.half_clear`](../ThreeBody/NearStart.lean#L54)
* [`Release.Contact.early`](../ThreeBody/NearStart.lean#L60)
* [`Release.Contact.initial_delay`](../ThreeBody/MinimumTime.lean#L18)
* [`Release.minimumTime_pos`](../ThreeBody/MinimumTime.lean#L31)
* [`Release.Contact.time_floor`](../ThreeBody/MinimumTime.lean#L34)

### A lower speed estimate and a forbidden region from the diameter

* [`Release.pullFloor_pos`](../ThreeBody/GravityFloor.lean#L21)
* [`Release.force_floor`](../ThreeBody/GravityFloor.lean#L24)
* [`Release.Contact.tensor_drop`](../ThreeBody/FallPressure.lean#L18)
* [`Release.speed_gain`](../ThreeBody/FallPressure.lean#L46)
* [`Release.Contact.speed_floor`](../ThreeBody/FallPressure.lean#L54)
* [`Release.Hill.inertia_eq`](../ThreeBody/HillGap.lean#L30)
* [`Release.Hill.inertia_pos`](../ThreeBody/HillGap.lean#L33)
* [`Release.Hill.ordinary_near`](../ThreeBody/HillGap.lean#L42)
* [`Release.Hill.potential_cont`](../ThreeBody/HillGap.lean#L47)
* [`Release.Hill.cap_pos`](../ThreeBody/HillGap.lean#L52)
* [`Release.Hill.gain_pos`](../ThreeBody/HillGap.lean#L60)
* [`Release.Hill.gain_cont`](../ThreeBody/HillGap.lean#L64)
* [`Release.Contact.final_pressure`](../ThreeBody/HillClosure.lean#L20)
* [`Release.FirstContact.gap`](../ThreeBody/HillClosure.lean#L41)
* [`Release.Hill.closure_gap`](../ThreeBody/HillClosure.lean#L59)
* [`Release.Hill.strictly_inside`](../ThreeBody/HillClosure.lean#L72)
* [`Release.Hill.scaled_positive`](../ThreeBody/HillScale.lean#L21)
* [`Release.Hill.scaled_line`](../ThreeBody/HillScale.lean#L24)
* [`Release.Hill.potential_pos`](../ThreeBody/HillScale.lean#L28)
* [`Release.Hill.scaled_potential`](../ThreeBody/HillScale.lean#L37)
* [`Release.Hill.scaled_inertia`](../ThreeBody/HillScale.lean#L42)
* [`Release.Hill.scaled_gain`](../ThreeBody/HillScale.lean#L47)
* [`Release.Hill.cubic`](../ThreeBody/HillRay.lean#L23)
* [`Release.Hill.cutoff_lt`](../ThreeBody/HillRay.lean#L41)
* [`Release.Hill.radial_limit`](../ThreeBody/HillRay.lean#L44)
* [`Release.Hill.excluded`](../ThreeBody/HillRay.lean#L54)
* [`Release.Hill.misses_every_shape`](../ThreeBody/HillRay.lean#L67)

### Enlarging all three sides and testing a curved comparison path

* [`Release.Spread.ray_norm`](../ThreeBody/Widen.lean#L23)
* [`Release.Spread.ray_pair`](../ThreeBody/Widen.lean#L26)
* [`Release.Spread.ray_mono`](../ThreeBody/Widen.lean#L30)
* [`Release.Spread.ray_away`](../ThreeBody/Widen.lean#L39)
* [`Release.Spread.wide_le`](../ThreeBody/Widen.lean#L52)
* [`Release.Spread.ray_neg`](../ThreeBody/WidenGaps.lean#L21)
* [`Release.Spread.wide_gaps`](../ThreeBody/WidenGaps.lean#L24)
* [`Release.Spread.sumCoeff_pos`](../ThreeBody/WidenEnergy.lean#L25)
* [`Release.Spread.sumCoeff_eq`](../ThreeBody/WidenEnergy.lean#L33)
* [`Release.Spread.harmonic_term`](../ThreeBody/WidenEnergy.lean#L38)
* [`Release.Spread.enlarged`](../ThreeBody/WidenEnergy.lean#L47)
* [`Release.Spread.widened`](../ThreeBody/WidenEnergy.lean#L55)
* [`Brake.ray_pressure`](../ThreeBody/TrialCurve.lean#L18)
* [`Brake.trialPrimitive_deriv`](../ThreeBody/TrialCurve.lean#L38)
* [`Brake.trialPrimitive_final`](../ThreeBody/TrialCurve.lean#L44)
* [`Brake.Arc.test_deriv`](../ThreeBody/TrialCurve.lean#L50)
* [`Brake.Arc.test_curve`](../ThreeBody/TrialIntegral.lean#L18)
* [`Brake.bow_deriv`](../ThreeBody/TrialIntegral.lean#L47)
* [`Brake.Arc.test_bow`](../ThreeBody/TrialEstimate.lean#L18)
* [`Brake.optimize_bow`](../ThreeBody/TrialEstimate.lean#L44)

### A uniform energy gap and a specific unattainable lineup

* [`Release.Spread.project_ray`](../ThreeBody/UniformGain.lean#L22)
* [`Release.Spread.adjusted`](../ThreeBody/UniformGain.lean#L27)
* [`Release.Spread.uniform_gain`](../ThreeBody/UniformGain.lean#L38)
* [`Release.Spread.portion_pos`](../ThreeBody/MassMargin.lean#L31)
* [`Release.Spread.margin_gt`](../ThreeBody/MassMargin.lean#L38)
* [`Release.Spread.kappa_square`](../ThreeBody/MassMargin.lean#L41)
* [`Release.Spread.gap_formula`](../ThreeBody/MassMargin.lean#L50)
* [`Release.Spread.margin_identity`](../ThreeBody/MassMargin.lean#L55)
* [`Release.Spread.end_floor`](../ThreeBody/MassMargin.lean#L71)
* [`Release.Spread.uniform_closure`](../ThreeBody/UniformExclusion.lean#L24)
* [`Release.Spread.fraction`](../ThreeBody/UniformExclusion.lean#L36)
* [`Release.Spread.interval`](../ThreeBody/UniformExclusion.lean#L43)
* [`Release.Spread.equal_factor`](../ThreeBody/UniformExclusion.lean#L54)
* [`Release.Spread.equal_exclusion`](../ThreeBody/UniformExclusion.lean#L64)
* [`Release.Missing.radius_pos`](../ThreeBody/MissingLine.lean#L26)
* [`Release.Missing.speed_pos`](../ThreeBody/MissingLine.lean#L27)
* [`Release.Missing.speed_sq`](../ThreeBody/MissingLine.lean#L28)
* [`Release.Missing.allowed_missing`](../ThreeBody/MissingLine.lean#L30)
* [`Release.Missing.lengths`](../ThreeBody/MissingLine.lean#L47)
* [`Release.Missing.no_spin`](../ThreeBody/MissingLine.lean#L53)
* [`Release.Missing.kinetic`](../ThreeBody/MissingLine.lean#L59)
* [`Release.Missing.energy`](../ThreeBody/MissingLine.lean#L70)
* [`Release.Missing.inward`](../ThreeBody/MissingLine.lean#L75)
* [`Release.Missing.transverse`](../ThreeBody/MissingLine.lean#L81)
* [`Release.Missing.example_missing`](../ThreeBody/MissingLine.lean#L87)

### Varying the release and the observation time together

* [`Release.Slice.rank`](../ThreeBody/ReleaseFamily.lean#L22)
* [`Release.Slice.render_cont`](../ThreeBody/ReleaseFamily.lean#L29)
* [`Release.Slice.Family.positive_time`](../ThreeBody/ReleaseFamily.lean#L65)
* [`Release.Slice.Family.cap`](../ThreeBody/ReleaseFamily.lean#L67)
* [`Release.Slice.Family.duration_continuous`](../ThreeBody/ReleaseFamily.lean#L71)
* [`Release.Slice.Family.at_end`](../ThreeBody/ReleaseFamily.lean#L79)
* [`Release.Slice.Family.position_cost`](../ThreeBody/ReleaseSpacing.lean#L25)
* [`Release.Slice.Family.distance_cost`](../ThreeBody/ReleaseSpacing.lean#L42)
* [`Release.Slice.Family.fixed_limit`](../ThreeBody/ReleaseSpacing.lean#L55)
* [`Release.Slice.Family.clock_mem`](../ThreeBody/ReleaseSample.lean#L27)
* [`Release.Slice.Family.clock_start`](../ThreeBody/ReleaseSample.lean#L31)
* [`Release.Slice.Family.clock_end`](../ThreeBody/ReleaseSample.lean#L33)
* [`Release.Slice.Family.sample_start`](../ThreeBody/ReleaseSample.lean#L37)
* [`Release.Slice.Family.sample_end`](../ThreeBody/ReleaseSample.lean#L41)
* [`Release.Slice.Family.clock_cont`](../ThreeBody/ReleaseSample.lean#L47)
* [`Release.Slice.Family.nearby_reference`](../ThreeBody/ReleaseSample.lean#L50)
* [`Release.Slice.Family.sample_cont`](../ThreeBody/ReleaseSample.lean#L65)
* [`Release.Slice.Family.size_eq`](../ThreeBody/ReleaseSlice.lean#L30)
* [`Release.Slice.Family.size_cont`](../ThreeBody/ReleaseSlice.lean#L33)
* [`Release.Slice.Family.size_strict`](../ThreeBody/ReleaseSlice.lean#L37)
* [`Release.Slice.Family.bounds`](../ThreeBody/ReleaseSlice.lean#L46)
* [`Release.Slice.Family.selected_exists`](../ThreeBody/ReleaseSlice.lean#L53)
* [`Release.Slice.Family.selected_size`](../ThreeBody/ReleaseSlice.lean#L64)
* [`Release.Slice.Family.selected_cont`](../ThreeBody/ReleaseSlice.lean#L68)
* [`Release.Slice.Family.level_cont`](../ThreeBody/ReleaseSlice.lean#L84)
* [`Release.Slice.Family.level_size`](../ThreeBody/ReleaseSlice.lean#L87)

### Taking a snapshot at a fixed size

* [`Release.Slice.real_iff`](../ThreeBody/SliceGeometry.lean#L28)
* [`Release.Slice.genuine.area`](../ThreeBody/SliceGeometry.lean#L33)
* [`Release.Slice.genuine.ordinary`](../ThreeBody/SliceGeometry.lean#L37)
* [`Release.Slice.lengths_scale`](../ThreeBody/SliceGeometry.lean#L41)
* [`Release.Slice.area_scale`](../ThreeBody/SliceGeometry.lean#L46)
* [`Release.Slice.genuine.scale`](../ThreeBody/SliceGeometry.lean#L50)
* [`Release.Slice.real_data`](../ThreeBody/SliceGeometry.lean#L56)
* [`Release.Slice.normalized`](../ThreeBody/SliceGeometry.lean#L62)
* [`Release.Slice.normalize_fixed`](../ThreeBody/SliceGeometry.lean#L70)
* [`Release.Slice.toLevel_scale`](../ThreeBody/SliceGeometry.lean#L75)
* [`Release.Slice.restore`](../ThreeBody/SliceGeometry.lean#L80)
* [`Release.Slice.Family.moment_mem`](../ThreeBody/SliceArrival.lean#L31)
* [`Release.Slice.Family.level_eq`](../ThreeBody/SliceArrival.lean#L34)
* [`Release.Slice.Family.start_size`](../ThreeBody/SliceArrival.lean#L38)
* [`Release.Slice.Family.end_size`](../ThreeBody/SliceArrival.lean#L41)
* [`Release.Slice.Family.start_case`](../ThreeBody/SliceArrival.lean#L44)
* [`Release.Slice.Family.inside`](../ThreeBody/SliceArrival.lean#L57)
* [`Release.Slice.Family.genuine_level`](../ThreeBody/SliceArrival.lean#L61)
* [`Release.Slice.Family.positive_hit`](../ThreeBody/SliceMotion.lean#L28)
* [`Release.Slice.Family.data_binding`](../ThreeBody/SliceMotion.lean#L60)
* [`Release.Slice.Family.segment`](../ThreeBody/SliceMotion.lean#L65)
* [`Release.Slice.Family.SegmentTo.unique`](../ThreeBody/SliceMotion.lean#L71)
* [`Release.Slice.Family.shape_cont`](../ThreeBody/SliceShape.lean#L32)
* [`Release.Slice.Family.shape_val`](../ThreeBody/SliceShape.lean#L41)
* [`Release.Slice.Family.shape_still`](../ThreeBody/SliceShape.lean#L44)
* [`Release.Slice.Family.shape_moving`](../ThreeBody/SliceShape.lean#L48)
* [`Release.Slice.Family.shape_iff`](../ThreeBody/SliceShape.lean#L61)
* [`Release.Slice.Family.shape_injective`](../ThreeBody/SliceShape.lean#L68)

### The whole set of triangle shapes occurs

* [`Release.Slice.local_plane`](../ThreeBody/SliceOpen.lean#L30)
* [`Release.Slice.Family.active_open`](../ThreeBody/SliceOpen.lean#L73)
* [`Release.Slice.Family.shape_open`](../ThreeBody/SliceOpen.lean#L77)
* [`Release.Slice.pool_compact`](../ThreeBody/SliceCompact.lean#L27)
* [`Release.Slice.Family.bounded_source`](../ThreeBody/SliceCompact.lean#L65)
* [`Release.Slice.target_cont`](../ThreeBody/SliceClosed.lean#L26)
* [`Release.Slice.target_real`](../ThreeBody/SliceClosed.lean#L31)
* [`Release.Slice.target_normal`](../ThreeBody/SliceClosed.lean#L35)
* [`Release.Slice.Family.cover_near`](../ThreeBody/SliceClosed.lean#L46)
* [`Release.Slice.Family.shape_closed`](../ThreeBody/SliceClosed.lean#L75)
* [`Release.Slice.Family.shape_onto`](../ThreeBody/SliceCover.lean#L28)
* [`Release.Slice.Family.shape_embedding`](../ThreeBody/SliceCover.lean#L48)
* [`Release.Slice.Family.select_segment`](../ThreeBody/SliceCover.lean#L57)

### One physical motion to a given noncollinear observation at fixed energy

* [`Release.Slice.interior_record`](../ThreeBody/InteriorArrival.lean#L24)
* [`Release.Slice.place_drop`](../ThreeBody/InteriorArrival.lean#L40)
* [`Release.Slice.interior`](../ThreeBody/InteriorArrival.lean#L49)
* [`Release.Slice.vector_cancel`](../ThreeBody/InteriorVelocity.lean#L24)
* [`Release.Slice.center_equation`](../ThreeBody/InteriorVelocity.lean#L27)
* [`Release.Slice.fixed_velocity`](../ThreeBody/InteriorVelocity.lean#L31)
* [`Release.Slice.fixed_at`](../ThreeBody/InteriorVelocity.lean#L54)
* [`Release.Slice.reverse_deriv`](../ThreeBody/InteriorUnique.lean#L22)
* [`Release.Slice.past`](../ThreeBody/InteriorUnique.lean#L28)
* [`Release.Slice.final_velocity`](../ThreeBody/InteriorUnique.lean#L43)
* [`Release.Slice.determined`](../ThreeBody/InteriorUnique.lean#L58)
* [`Release.Slice.snapshot`](../ThreeBody/InteriorUnique.lean#L67)

### Reading a noncollinear snapshot continuously

* [`Release.Slice.Family.rank_of_sample`](../ThreeBody/SampleInjective.lean#L28)
* [`Release.Slice.Family.gain_of_sample`](../ThreeBody/SampleInjective.lean#L35)
* [`Release.Slice.Family.initial_of_sample`](../ThreeBody/SampleInjective.lean#L42)
* [`Release.Slice.Family.forward`](../ThreeBody/SampleInjective.lean#L47)
* [`Release.Slice.Family.zero_source`](../ThreeBody/SampleInjective.lean#L53)
* [`Release.Slice.Family.sample_source`](../ThreeBody/SampleInjective.lean#L62)
* [`Release.Slice.Family.sample_injective`](../ThreeBody/SampleInjective.lean#L73)
* [`Release.Slice.Family.all_levels`](../ThreeBody/SampleInverse.lean#L28)
* [`Release.Slice.Family.sample_inverse`](../ThreeBody/SampleInverse.lean#L39)
* [`Release.Slice.Family.time_limit`](../ThreeBody/SampleInverse.lean#L68)
* [`Release.Slice.Family.reachable_iff`](../ThreeBody/ReadSnapshot.lean#L28)
* [`Release.Slice.Family.read_spec`](../ThreeBody/ReadSnapshot.lean#L64)
* [`Release.Slice.Family.read_unique`](../ThreeBody/ReadSnapshot.lean#L70)
* [`Release.Slice.Family.read_continuous`](../ThreeBody/ReadSnapshot.lean#L74)
* [`Release.Slice.Family.duration_zero`](../ThreeBody/ReadSnapshot.lean#L84)

### Changing length, velocity and time units in the equations of motion

* [`Release.Slice.factor_pos`](../ThreeBody/ScaleGravity.lean#L25)
* [`Release.Slice.factor_cont`](../ThreeBody/ScaleGravity.lean#L27)
* [`Release.Slice.scale_pull`](../ThreeBody/ScaleGravity.lean#L32)
* [`Release.Slice.scale_accel`](../ThreeBody/ScaleGravity.lean#L38)
* [`Release.Slice.scale_rank`](../ThreeBody/ScaleGravity.lean#L46)
* [`Release.Slice.scale_binding`](../ThreeBody/ScaleGravity.lean#L50)
* [`Release.Slice.scale_speed`](../ThreeBody/ScaleGravity.lean#L55)
* [`Release.Slice.scale_force`](../ThreeBody/ScaleGravity.lean#L60)
* [`Release.Slice.scaled_drop`](../ThreeBody/ChangeScale.lean#L22)
* [`Release.Slice.scaled_contact`](../ThreeBody/ChangeScale.lean#L30)
* [`Release.Slice.scaled_first`](../ThreeBody/ChangeScale.lean#L41)
* [`Release.Slice.scaled_source`](../ThreeBody/ChangeScale.lean#L49)
* [`Release.Slice.scaled_finish`](../ThreeBody/ChangeScale.lean#L53)

### One fall from rest to a noncollinear target at any prescribed time

* [`Release.Slice.Family.price`](../ThreeBody/SmallTarget.lean#L25)
* [`Release.Slice.Family.first_scale`](../ThreeBody/SmallTarget.lean#L39)
* [`Release.Slice.Family.match_clock`](../ThreeBody/ScaleClock.lean#L28)
* [`Release.Slice.Family.along_spec`](../ThreeBody/ScaleClock.lean#L50)
* [`Release.Slice.Family.along_cont`](../ThreeBody/ScaleClock.lean#L56)
* [`Release.Slice.Family.any_duration`](../ThreeBody/ScaleClock.lean#L66)
* [`Release.Slice.dated_distances`](../ThreeBody/DatedSnapshot.lean#L24)
* [`Release.Slice.determined_by_time`](../ThreeBody/DatedSnapshot.lean#L40)
* [`Release.Slice.dated_snapshot`](../ThreeBody/DatedSnapshot.lean#L48)

### A fixed first lineup, with or without a collision, at a prescribed time

* [`Release.Slice.Family.last_eq`](../ThreeBody/LineClock.lean#L32)
* [`Release.Slice.Family.last_sample`](../ThreeBody/LineClock.lean#L40)
* [`Release.Slice.Family.last_cont`](../ThreeBody/LineClock.lean#L45)
* [`Release.Slice.Family.line_duration`](../ThreeBody/LineClock.lean#L55)
* [`Release.Slice.date_of_lengths`](../ThreeBody/DatedLine.lean#L33)
* [`Release.Slice.unique_release`](../ThreeBody/DatedLine.lean#L43)
* [`Release.Slice.ray_small`](../ThreeBody/DatedLine.lean#L52)
* [`Release.Slice.all_late`](../ThreeBody/DatedLine.lean#L67)
* [`Release.Slice.ordinary_delay`](../ThreeBody/DatedLine.lean#L76)
* [`Release.Slice.ray_collision`](../ThreeBody/DatedCollision.lean#L24)
* [`Release.Slice.dated_collision`](../ThreeBody/DatedCollision.lean#L47)
* [`Release.Slice.every_time_iff`](../ThreeBody/DatedCollision.lean#L63)

### The continuous relation between flight time and energy

* [`Release.Slice.ticket.negative`](../ThreeBody/FlightSchedule.lean#L30)
* [`Release.Slice.ticket.before`](../ThreeBody/FlightSchedule.lean#L34)
* [`Release.Slice.ticket.energy`](../ThreeBody/FlightSchedule.lean#L39)
* [`Release.Slice.pressure_end`](../ThreeBody/FlightSchedule.lean#L45)
* [`Release.Slice.ticket.lower`](../ThreeBody/FlightSchedule.lean#L56)
* [`Release.Slice.schedule`](../ThreeBody/FlightSchedule.lean#L66)
* [`Release.Slice.triangle_schedule`](../ThreeBody/TimeEnergy.lean#L24)
* [`Release.Slice.collision_energy`](../ThreeBody/TimeEnergy.lean#L38)
* [`Release.Slice.collision_schedule`](../ThreeBody/TimeEnergy.lean#L56)

### Three unequal masses and a 3–4–5 observation

* [`Release.Slice.RightTriangle.lengths`](../ThreeBody/SnapshotExample.lean#L31)
* [`Release.Slice.RightTriangle.rank`](../ThreeBody/SnapshotExample.lean#L38)
* [`Release.Slice.RightTriangle.binding`](../ThreeBody/SnapshotExample.lean#L42)
* [`Release.Slice.RightTriangle.limit`](../ThreeBody/SnapshotExample.lean#L47)
* [`Release.Slice.RightTriangle.cannot_start_far`](../ThreeBody/SnapshotExample.lean#L57)
* [`Release.Slice.RightTriangle.fixed_energy`](../ThreeBody/SnapshotExample.lean#L66)
* [`Release.Slice.RightTriangle.fixed_time`](../ThreeBody/SnapshotExample.lean#L79)

### Compact limits and extension of ordinary flows

* [`Release.FlowPiece.limit`](../ThreeBody/CompactFlow.lean#L16)
* [`Release.compact_flow`](../ThreeBody/CompactFlow.lean#L29)
* [`Release.OpenFlow.prefix`](../ThreeBody/OpenFlow.lean#L21)
* [`Release.OpenFlow.same`](../ThreeBody/OpenFlow.lean#L25)
* [`Release.combine_pieces`](../ThreeBody/OpenFlow.lean#L31)
* [`Release.compact_open_flow`](../ThreeBody/OpenFlow.lean#L66)
* [`Release.extend_until`](../ThreeBody/CompactEnd.lean#L16)

### Following the position, velocity and comparison form together

* [`Release.Edge.safe_near`](../ThreeBody/JointField.lean#L40)
* [`Release.Edge.project_smooth`](../ThreeBody/JointField.lean#L43)
* [`Release.Edge.load_smooth`](../ThreeBody/JointField.lean#L47)
* [`Release.Edge.joint_smooth`](../ThreeBody/JointField.lean#L62)
* [`Release.Edge.origin_cont`](../ThreeBody/JointField.lean#L77)
* [`Release.Edge.pair_zero`](../ThreeBody/JointField.lean#L82)
* [`Release.Edge.tensor_cont`](../ThreeBody/JointDrop.lean#L24)
* [`Release.Edge.pair_cont`](../ThreeBody/JointDrop.lean#L37)
* [`Release.Edge.pair_deriv`](../ThreeBody/JointDrop.lean#L42)
* [`Release.Edge.record_at`](../ThreeBody/JointDrop.lean#L52)
* [`Release.Edge.record_zero`](../ThreeBody/JointDrop.lean#L55)
* [`Release.Edge.recorded`](../ThreeBody/JointDrop.lean#L60)
* [`Release.Edge.form_bound`](../ThreeBody/JointBound.lean#L22)
* [`Release.Edge.form_sandwich`](../ThreeBody/JointBound.lean#L39)
* [`Release.Edge.tensor_bound`](../ThreeBody/JointBound.lean#L51)
* [`Release.Edge.positive_at_end`](../ThreeBody/PressurePole.lean#L22)
* [`Release.Edge.gram_deriv`](../ThreeBody/PressurePole.lean#L53)
* [`Release.Edge.stops`](../ThreeBody/PressurePole.lean#L68)
* [`Release.Edge.binding_cap`](../ThreeBody/PhasePool.lean#L26)
* [`Release.Edge.v_limit`](../ThreeBody/PhasePool.lean#L37)
* [`Release.Edge.distance_from_start`](../ThreeBody/PhasePool.lean#L52)
* [`Release.Edge.in_pool`](../ThreeBody/PhasePool.lean#L73)
* [`Release.Edge.Approach.positive`](../ThreeBody/Approaching.lean#L44)
* [`Release.Edge.Approach.ordinary_start`](../ThreeBody/Approaching.lean#L50)
* [`Release.Edge.Approach.before_end`](../ThreeBody/Approaching.lean#L70)
* [`Release.Edge.Approach.source_limit`](../ThreeBody/Approaching.lean#L76)
* [`Release.Edge.Approach.compact_prefix`](../ThreeBody/Approaching.lean#L81)

### The lifetime and final distances are independent of approach

* [`Release.Edge.survives.longer`](../ThreeBody/EdgeClock.lean#L27)
* [`Release.Edge.Approach.joint_limit`](../ThreeBody/EdgeClock.lean#L39)
* [`Release.Edge.Approach.no_extension`](../ThreeBody/EdgeClock.lean#L47)
* [`Release.Edge.Approach.lifetime`](../ThreeBody/EdgeClock.lean#L59)
* [`Release.Edge.Approach.same_time`](../ThreeBody/EdgeClock.lean#L69)
* [`Release.Edge.Approach.phase_limit`](../ThreeBody/EdgeReading.lean#L28)
* [`Release.Edge.Approach.end_gap`](../ThreeBody/EdgeReading.lean#L39)
* [`Release.Edge.Approach.reading`](../ThreeBody/EdgeReading.lean#L48)
* [`Release.Edge.Approach.same_record`](../ThreeBody/EdgeReading.lean#L60)

### Properness and extension to every ordinary flat release

* [`Release.Edge.entry_mem`](../ThreeBody/EdgeGraph.lean#L32)
* [`Release.Edge.sequence_of`](../ThreeBody/EdgeGraph.lean#L35)
* [`Release.Edge.render_at`](../ThreeBody/EdgeGraph.lean#L43)
* [`Release.Edge.full_start`](../ThreeBody/EdgeGraph.lean#L51)
* [`Release.Edge.realized_limit`](../ThreeBody/EdgeGraph.lean#L63)
* [`Release.Edge.single_valued`](../ThreeBody/EdgeGraph.lean#L82)
* [`Release.Edge.source_cont`](../ThreeBody/EdgeProper.lean#L29)
* [`Release.Edge.finish_cont`](../ThreeBody/EdgeProper.lean#L32)
* [`Release.Edge.duration_cont`](../ThreeBody/EdgeProper.lean#L35)
* [`Release.Edge.extent`](../ThreeBody/EdgeProper.lean#L40)
* [`Release.Edge.proper_by_bound`](../ThreeBody/EdgeProper.lean#L59)
* [`Release.Edge.source_proper`](../ThreeBody/EdgeProper.lean#L74)
* [`Release.Edge.finish_proper`](../ThreeBody/EdgeProper.lean#L86)
* [`Release.Edge.im_limit`](../ThreeBody/EdgeRange.lean#L30)
* [`Release.Edge.sources`](../ThreeBody/EdgeRange.lean#L43)
* [`Release.Edge.finishes`](../ThreeBody/EdgeRange.lean#L47)
* [`Release.Edge.source_embedding`](../ThreeBody/EdgeRange.lean#L51)
* [`Release.Edge.target_closed`](../ThreeBody/EdgeRange.lean#L60)
* [`Release.Edge.final_line`](../ThreeBody/EdgeRange.lean#L66)
* [`Release.Edge.above_energy`](../ThreeBody/EdgeRange.lean#L71)
* [`Release.Edge.release_at`](../ThreeBody/EdgeRange.lean#L77)
* [`Release.Edge.ordinary_input`](../ThreeBody/EdgeRange.lean#L83)
* [`Release.Edge.bend_distances`](../ThreeBody/FlatSources.lean#L27)
* [`Release.Edge.bend_triangle`](../ThreeBody/FlatSources.lean#L32)
* [`Release.Edge.collinear_form`](../ThreeBody/FlatSources.lean#L40)
* [`Release.Edge.limit_of_bent`](../ThreeBody/FlatSources.lean#L51)
* [`Release.Edge.ordinary_iff`](../ThreeBody/FlatSources.lean#L69)
* [`Release.Edge.all_starts`](../ThreeBody/FlatSources.lean#L74)
* [`Release.Edge.all_sources`](../ThreeBody/FlatSources.lean#L84)
* [`Release.Edge.old_finish`](../ThreeBody/EdgeOrdinary.lean#L28)
* [`Release.Edge.old_source`](../ThreeBody/EdgeOrdinary.lean#L35)
* [`Release.Edge.interior_iff`](../ThreeBody/EdgeOrdinary.lean#L38)
* [`Release.Edge.triangle_iff`](../ThreeBody/EdgeOrdinary.lean#L47)
* [`Release.Edge.all_singular`](../ThreeBody/EdgeOrdinary.lean#L54)
* [`Release.Edge.added_ordinary`](../ThreeBody/EdgeOrdinary.lean#L68)
* [`Release.Edge.frontier_iff`](../ThreeBody/EdgeOrdinary.lean#L75)
* [`Release.Edge.forward_source`](../ThreeBody/ClosedRelease.lean#L31)
* [`Release.Edge.extension`](../ThreeBody/ClosedRelease.lean#L41)
* [`Release.Edge.original`](../ThreeBody/ClosedRelease.lean#L52)
* [`Release.Edge.limit_record`](../ThreeBody/ClosedRelease.lean#L60)
* [`Release.Edge.added_iff`](../ThreeBody/ClosedRelease.lean#L69)
* [`Release.Edge.clock_prescription`](../ThreeBody/ClosedRelease.lean#L73)

### Regularity of the limiting gravitational motion

* [`Release.Edge.least_cont`](../ThreeBody/EndClearance.lean#L24)
* [`Release.Edge.least_pos_iff`](../ThreeBody/EndClearance.lean#L25)
* [`Release.Edge.separated_iff`](../ThreeBody/EndClearance.lean#L27)
* [`Release.Edge.compact_floor`](../ThreeBody/EndClearance.lean#L30)
* [`Release.Edge.full_clearance`](../ThreeBody/EndClearance.lean#L48)
* [`Release.Edge.Approach.separated_phase`](../ThreeBody/EdgeExtend.lean#L28)
* [`Release.Edge.Approach.extend_ordinary`](../ThreeBody/EdgeExtend.lean#L41)

### Comparing two falls even if the starting area vanishes

* [`Brake.Support.start`](../ThreeBody/Support.lean#L33)
* [`Brake.Support.cut`](../ThreeBody/Support.lean#L35)
* [`Brake.Support.energy`](../ThreeBody/Support.lean#L53)
* [`Brake.Support.radial_deriv`](../ThreeBody/Support.lean#L63)
* [`Brake.Support.tail_limit`](../ThreeBody/SupportGauge.lean#L20)
* [`Brake.Support.small_change`](../ThreeBody/SupportGauge.lean#L36)
* [`Brake.Support.end_difference`](../ThreeBody/SupportGauge.lean#L50)
* [`Brake.Support.loss_nonneg`](../ThreeBody/SupportCompare.lean#L28)
* [`Brake.Support.both_deriv`](../ThreeBody/SupportCompare.lean#L32)
* [`Brake.Support.both_mono`](../ThreeBody/SupportCompare.lean#L41)
* [`Brake.Support.common_end`](../ThreeBody/SupportCompare.lean#L52)
* [`Brake.Support.lengths`](../ThreeBody/SupportCompare.lean#L61)
* [`Brake.Support.wait_deriv`](../ThreeBody/SupportWait.lean#L28)
* [`Brake.Support.rate_bound`](../ThreeBody/SupportWait.lean#L34)
* [`Brake.Support.cannot_wait`](../ThreeBody/SupportWait.lean#L45)
* [`Brake.Support.wait_positive`](../ThreeBody/SupportWait.lean#L61)
* [`Brake.Support.energy_lt`](../ThreeBody/SupportClock.lean#L20)
* [`Brake.Support.history`](../ThreeBody/SupportClock.lean#L42)

### The inverse up to the frontier of the image

* [`Release.Edge.instant_cont`](../ThreeBody/EdgePass.lean#L31)
* [`Release.Edge.virial_cont`](../ThreeBody/EdgePass.lean#L37)
* [`Release.Edge.Approach.match_radial`](../ThreeBody/EdgePass.lean#L46)
* [`Release.Edge.Approach.comparison_bounds`](../ThreeBody/EdgePass.lean#L56)
* [`Release.Edge.columns_flow`](../ThreeBody/EdgeSupport.lean#L27)
* [`Release.Edge.Approach.supported`](../ThreeBody/EdgeSupport.lean#L45)
* [`Release.Edge.ordinary_history`](../ThreeBody/EdgeInverse.lean#L26)
* [`Release.Edge.finish_embedding`](../ThreeBody/EdgeInverse.lean#L61)
* [`Release.Edge.proper_embedding`](../ThreeBody/ClosedLineups.lean#L26)
* [`Release.Edge.reverse_limit`](../ThreeBody/ClosedLineups.lean#L36)
* [`Release.Edge.outline_eq`](../ThreeBody/ClosedLineups.lean#L53)
* [`Release.Edge.frontier_release`](../ThreeBody/ClosedLineups.lean#L75)

### The closed disk of shapes with three binary points omitted

* [`Release.Edge.Approach.remains_flat`](../ThreeBody/FlatFall.lean#L28)
* [`Release.Edge.Approach.flat_fall`](../ThreeBody/FlatFall.lean#L41)
* [`Release.Edge.sides_cont`](../ThreeBody/FlatChart.lean#L33)
* [`Release.Edge.ratio_at`](../ThreeBody/FlatChart.lean#L35)
* [`Release.Edge.ordinary_sides`](../ThreeBody/FlatChart.lean#L44)
* [`Release.Edge.model_distances`](../ThreeBody/FlatChart.lean#L48)
* [`Release.Edge.ratio_scale`](../ThreeBody/FlatChart.lean#L61)
* [`Release.Edge.render_ratio`](../ThreeBody/FlatChart.lean#L77)
* [`Release.Edge.source_spec`](../ThreeBody/ShapeChart.lean#L27)
* [`Release.Edge.source_sides`](../ThreeBody/ShapeChart.lean#L36)
* [`Release.Edge.shape_mem`](../ThreeBody/ShapeChart.lean#L41)
* [`Release.Edge.shape_return`](../ThreeBody/ShapeChart.lean#L49)
* [`Release.Edge.to_source`](../ThreeBody/ShapeChart.lean#L57)
* [`Release.Edge.denom`](../ThreeBody/ShapeDisk.lean#L31)
* [`Release.Edge.norm_compare`](../ThreeBody/ShapeDisk.lean#L37)
* [`Release.Edge.circle_unit`](../ThreeBody/ShapeDisk.lean#L44)
* [`Release.Edge.denom_inv`](../ThreeBody/ShapeDisk.lean#L51)
* [`Release.Edge.half_circle`](../ThreeBody/ShapeDisk.lean#L59)
* [`Release.Edge.circle_half`](../ThreeBody/ShapeDisk.lean#L68)
* [`Release.Edge.circle_mem`](../ThreeBody/ShapeDisk.lean#L74)
* [`Release.Edge.half_mem`](../ThreeBody/ShapeDisk.lean#L91)
* [`Release.Edge.source_line`](../ThreeBody/DiskBoundary.lean#L26)
* [`Release.Edge.byShape_closed`](../ThreeBody/DiskBoundary.lean#L43)
* [`Release.Edge.byShape_outline`](../ThreeBody/DiskBoundary.lean#L47)
* [`Release.Edge.shape_range`](../ThreeBody/DiskBoundary.lean#L53)
* [`Release.Edge.disk_boundary`](../ThreeBody/DiskBoundary.lean#L62)

### The three boundary arcs and their middle labels

* [`Release.Edge.margin_cont`](../ThreeBody/FlatOrder.lean#L37)
* [`Release.Edge.sign_margin`](../ThreeBody/FlatOrder.lean#L40)
* [`Release.Edge.middle_unique`](../ThreeBody/FlatOrder.lean#L46)
* [`Release.Edge.same_middle`](../ThreeBody/FlatOrder.lean#L51)
* [`Release.Edge.order_kept`](../ThreeBody/FlatOrder.lean#L71)
* [`Release.Edge.real_mem`](../ThreeBody/ShapeEdges.lean#L29)
* [`Release.Edge.real_side`](../ThreeBody/ShapeEdges.lean#L32)
* [`Release.Edge.interval_ordinary`](../ThreeBody/ShapeEdges.lean#L40)
* [`Release.Edge.between_closed`](../ThreeBody/ShapeEdges.lean#L46)
* [`Release.Edge.edge_range`](../ThreeBody/ShapeEdges.lean#L49)
* [`Release.Edge.edge_embedding`](../ThreeBody/ShapeEdges.lean#L61)
* [`Release.Edge.covers`](../ThreeBody/ShapeEdges.lean#L71)
* [`Release.Edge.arc_embedding`](../ThreeBody/BoundaryArcs.lean#L30)
* [`Release.Edge.arc_result`](../ThreeBody/BoundaryArcs.lean#L35)
* [`Release.Edge.three_arcs`](../ThreeBody/BoundaryArcs.lean#L56)
* [`Release.Edge.disjoint_arcs`](../ThreeBody/BoundaryArcs.lean#L72)
* [`Release.Edge.on_arc`](../ThreeBody/BoundaryArcs.lean#L79)

### First and last boundary scales on every ordinary ray

* [`Release.Edge.ray_near`](../ThreeBody/LineRadius.lean#L26)
* [`Release.Edge.radius_lt_one`](../ThreeBody/LineRadius.lean#L41)
* [`Release.Edge.first_exit`](../ThreeBody/LineRadius.lean#L47)
* [`Release.Edge.radial_window`](../ThreeBody/LineWindow.lean#L26)
* [`Release.Edge.arc_hits_direction`](../ThreeBody/LineWindow.lean#L54)
* [`Release.Edge.single_cutoff`](../ThreeBody/LineWindow.lean#L69)
