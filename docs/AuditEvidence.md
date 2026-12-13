# Close encounters, measurements and repeated crossings

[Proof index](ProofIndex.md#complete-axiom-audit) · [Lean audit](../Audit.lean) · [Verification](Verification.md)

## Seven close passes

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

## Work and precision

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

## Measurement and reconstruction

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

## Twenty-two independent input changes

**Consequences of the reported coefficients and real error bounds, including the gap between consecutive times**

* [`Seven.Cube.of_coefficients`](../ThreeBody/SevenCube.lean#L99)
* [`Seven.Cube.entries`](../ThreeBody/SevenCube.lean#L123)
* [`Seven.Cube.separation`](../ThreeBody/SevenCube.lean#L128)
* [`Seven.Cube.table`](../ThreeBody/SevenCube.lean#L139)

## The maximum and number of crossings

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

## From numerical readings to a rigorous error bound

* [`Lobe.Bounds.turn_error`](../ThreeBody/TurnError.lean#L22)
* [`Lobe.Bounds.three_readings`](../ThreeBody/TurnError.lean#L67)
* [`Lobe.Clock.width`](../ThreeBody/TurnError.lean#L98)
* [`Lobe.Bounds.parabola`](../ThreeBody/TangentBounds.lean#L73)
* [`Lobe.Bounds.height_from_slope`](../ThreeBody/TangentBounds.lean#L87)
* [`Lobe.LogRadius.fast`](../ThreeBody/LogRadius.lean#L33)
* [`Lobe.LogRadius.step`](../ThreeBody/LogRadius.lean#L54)
* [`Lobe.Shots.slope`](../ThreeBody/ThreeReadings.lean#L43)
* [`Lobe.Shots.residual`](../ThreeBody/ThreeReadings.lean#L60)

## Crossing records with arbitrary repetitions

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

## Matching the local passages on finite or infinite lists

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

## Counting the surviving phases in 36 observations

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
