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
| Energy in some open interval immediately below zero | At least two launches with different times, for every starting triangle | [`physical_negative`](../ThreeBody/PhysicalLaunch.lean#L66) |

The [equivalence theorem](../ThreeBody/RestoreFall.lean#L77) converts this problem to [a two-column path](../ThreeBody/Flight.lean#L21) in reverse time with [a prescribed endpoint velocity](../ThreeBody/FlightExists.lean#L91). The proof checks the equations in both directions. At time zero [the physical velocity](../ThreeBody/LaunchReadings.lean#L22) and [the rate of change of size](../ThreeBody/LaunchReadings.lean#L31) agree with the right derivatives.

The [argument](DirectCollapse.md) uses classical existence. It supplies no general algorithm for computing the velocity or recognizing a candidate from rounded coordinates. The negative-energy theorem supplies neither an exact count nor numerical endpoints of the interval.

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

## Complete axiom audit

These 207 declarations are grouped by their role in the proofs. The [verification guide](Verification.md) also lists the source modules.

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
