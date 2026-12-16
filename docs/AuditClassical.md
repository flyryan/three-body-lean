# Direct collapse, first alignment and the Euler action

[Proof index](ProofIndex.md#complete-axiom-audit) · [Lean audit](../Audit.lean) · [Verification](Verification.md)

## Direct collapse

**Forces and area in the physical and reduced descriptions**

* [`Gaps.resolved_x`](../ThreeBody/ForceFrame.lean#L66)
* [`Gaps.resolved_y`](../ThreeBody/ForceFrame.lean#L73)
* [`Gaps.xy_rank`](../ThreeBody/ForceFrame.lean#L81)
* [`Masses.center_accel`](../ThreeBody/PhysicalForces.lean#L58)
* [`Masses.project_accel`](../ThreeBody/PhysicalForces.lean#L72)
* [`Masses.gap_accel`](../ThreeBody/GapCommutation.lean#L34)
* [`Masses.gapMatrix_commute_iff`](../ThreeBody/GapCommutation.lean#L44)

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

## First alignment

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

## Euler action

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
