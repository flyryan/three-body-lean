# Which claims does Lean check?

**Separate proof packages** · [Turning planes](../papers/turning/README.md#find-the-proofs) · [Escape identities and velocity choices](../papers/escape/Statements.md) · [Prescribed rates](../papers/prescribed/README.md#where-the-proof-lives). Their declarations are outside the main library counts. [Experimental work and gaps](../experiments/README.md) are indexed separately.

[Project](../README.md) · [Run the checks](Verification.md) · [Complete audit by topic](#complete-axiom-audit) · [Axiom audit](../Audit.lean) · [Other findings](../README.md#all-findings)

A **definition** spells out which motions or paths count. A **theorem** proves a claim about them. The first links in each section lead to the definitions, followed by the results. Check the section around each declaration for shared variables and assumptions.

The audit links give the source file and line number. If GitHub offers **View raw** for a large file, open it in a text editor. A link ending in `#L418` points to line 418.

The index includes every declaration in the [axiom audit](../Audit.lean). Many are intermediate steps in a single proof. The [script](../verify.sh) checks that the list covers every public lemma and theorem in the proof modules. It also replays those modules in Lean’s kernel. None of those checks establishes priority or equivalence to an informal statement in a paper.

The turning-plane proofs have separate builds. For [distinct limiting velocities](../albouy/Wintner/Bank/Answer.lean#L79), see the [general assumptions](../albouy/Wintner/README.md#when-it-applies). For [a repeated limiting velocity in a triangle](../albouy/Wintner/paired/Tern/Answer.lean#L34), see the [proof guide](../albouy/Wintner/paired/Derivation.md) and the [axis statement](../albouy/Wintner/paired/ProbeEndpoint.lean#L42). The [exact mass test for existence](../albouy/Wintner/paired/arrival/ParabolicEscape/Answer.lean#L20) uses a [construction on a future interval](../albouy/Wintner/paired/arrival/README.md).

With all four limiting velocities prescribed, the [two tests](../albouy/Wintner/paired/triangles/VelocityTriangle/Choice.lean#L30) give exact criteria for either symmetry. See the [diagnosis on an ordinary interval](../albouy/Wintner/paired/triangles/VelocityTriangle/Mode.lean#L30) and [why the plane never stops turning](../albouy/Wintner/paired/triangles/ProbeAlways.lean#L64).

The [angular momentum criterion](../albouy/Wintner/paired/rotor/Rotor/Answer.lean#L15) specifies the vector at one time. See [the full turning law](../albouy/Wintner/paired/rotor/Rotor/Motion.lean#L16), [necessity from position limits](../albouy/Wintner/paired/rotor/Rotor/Criterion.lean#L13) and [the exact set of signed limiting rates](../albouy/Wintner/paired/rotor/Rotor/Answer.lean#L49).

For four prescribed limiting velocities the [existence criterion](../albouy/Wintner/diagram/Compass/Criterion.lean#L44) uses one symmetry test. The [rational calculator](../albouy/Wintner/diagram/Survey/Verdict.lean#L65) distinguishes impossibility from the two cases it cannot decide. See [how to run it](../albouy/Wintner/diagram/README.md#run-the-test).

For distinct velocities on a line, the [offset criterion](../albouy/Wintner/shear/Firth/Answer.lean#L58) forces central inversion outside a finite set of shears. The [classification for all shears](../albouy/Wintner/shear/Firth/Realize.lean#L95) lists exactly which masses admit examples for every shear.

For four equally spaced velocities the [full symmetry theorem](../albouy/Wintner/steps/EqualStep/Reversal.lean#L47) and [converse](../albouy/Wintner/steps/EqualStep/Criterion.lean#L55) require no shear assumption. The [extended calculator](../albouy/Wintner/steps/StepTest/Verdict.lean#L20) rules out asymmetric central diagrams at this spacing.

For four distinct limiting velocities on a line, [algebraically independent mass ratios](../albouy/Wintner/uneven/LinePack/Physical.lean#L16) force a fixed plane under eventual coplanarity. A [rational example](../albouy/Wintner/uneven/LinePack/Sample.lean#L45) has gaps in the ratio 2 to 1 to 3. See also [existence in a fixed plane](../albouy/Wintner/uneven/LineControl/Realize.lean#L24) and [the calculator theorem](../albouy/Wintner/uneven/LineTest/Verdict.lean#L62).

For the same motion assumptions, [one rational polynomial](../albouy/Wintner/uneven/masses/LineOpen/Theorem.lean#L41) covers all turning examples in mass-ratio space. See [the count on any finite grid](../albouy/Wintner/uneven/masses/MassCount/Bounds.lean#L34), [open sets around rational lists](../albouy/Wintner/uneven/masses/LineOpen/Stable.lean#L17) and [one direction of increase for every starting list](../albouy/Wintner/uneven/masses/MassPath/Result.lean#L15).

For a prescribed order, [the exact reflection test](../albouy/Wintner/uneven/masses/spacing/LineCensus/Mirror.lean#L38) applies to masses A, B, B, A. With any other order [at most one gap pattern up to scale](../albouy/Wintner/uneven/masses/spacing/LineCensus/Gaps.lean) survives. See [the mass-count threshold](../albouy/Wintner/uneven/masses/spacing/LineBalance/Threshold.lean#L66) and [the bounds on all seven inputs](../albouy/Wintner/uneven/masses/spacing/LineBalance/Scale.lean#L16).

For all twelve orders up to reversal, [the interval proof](../albouy/Wintner/uneven/masses/spacing/box/LineBox/Conclusion.lean#L48) includes masses within $10^{-60}$ of 1, 2, 3 and 4 after division by one positive scale. The [reading guide](../albouy/Wintner/uneven/masses/spacing/box/README.md) explains why even the last candidate spacings force a fixed plane.

With four distinct limiting velocities on one line, [the shear test](../albouy/Wintner/uneven/masses/spacing/profiles/LineBridge/Results.lean#L66) decides existence outside zero and the two half values. For unpaired masses, [the remaining alternatives](../albouy/Wintner/uneven/masses/spacing/profiles/LineZero/Physical.lean#L33) bound late motions at half shear and pairs of columns at zero shear. The [paper](../albouy/Wintner/uneven/masses/spacing/profiles/Profiles.pdf) explains the difference.

The [finite list theorem](../albouy/Wintner/uneven/masses/spacing/profiles/finite/LineFibre/Dichotomy.lean#L59) classifies the mass lists that allow infinitely many distinct late motions in this setting. Paired masses give [a continuum](../albouy/Wintner/uneven/masses/spacing/profiles/finite/LineFibre/Dichotomy.lean#L29). Otherwise the bound is [672](../albouy/Wintner/uneven/masses/spacing/profiles/finite/LineFibre/Physical.lean#L39). The [paper](../albouy/Wintner/uneven/masses/spacing/profiles/finite/FiniteMotions.pdf) explains the equivalence on labelled motions.

For four collinear limiting velocities, the [polynomial restriction](../albouy/Wintner/uneven/masses/spacing/profiles/finite/sites/LineCurve/Barrier.lean#L26) holds even when all masses vary. With a [sufficiently large middle gap](../albouy/Wintner/uneven/masses/spacing/profiles/finite/sites/LineCluster/Physical.lean#L55), a turn is possible exactly when both the gaps and the masses agree with their reversals. The [paper](../albouy/Wintner/uneven/masses/spacing/profiles/finite/sites/VelocitySites.pdf) gives the sharp threshold.

The one-orbit results have separate Lean packages. See the [statement and audit guide for state equations](../albouy/problem3/ordinary/Verification.md), the [single observation with time](../albouy/problem3/time/README.md#formal-statements) and the [several-date comparison](../albouy/problem3/dates/README.md#formal-statements).

For three bodies that stay on a line, see [the single-arc result](../albouy/problem3/line/lean/proof/LineCompleteFinal.lean#L21) and [the complete classification at fixed energy and angular momentum](../albouy/problem3/line/lean/proof/LineCatalogDescription.lean#L13). The [guide](../albouy/problem3/line/Verification.md) explains the conditions when those quantities vary.

Start with the [two right triangles](#the-two-right-triangles), [escape](#escape-and-the-remaining-pair), [near misses](#near-misses-collision-velocities-and-probability), [measurements](#long-term-motion-and-what-we-can-observe), [one collision](#how-much-a-single-collision-reveals) or [direct collapse](#1-direct-collapse).

## The two right triangles

The following calculations have separate axiom reports in addition to the library audit.

| Calculation | What to inspect | Reproduction |
|---|---|---|
| 36–77–85 right triangle | [410 steps, two escape tests and four final declarations](../RightTriangle.lean) | [Nine proof blocks](RightTriangle.md#reproduction) |
| Burrau’s triangle | [3,896 steps and eleven final declarations](../BurrauKernel.lean#L97), including [the planar result](../BurrauKernel.lean#L163) | [82 proof blocks](Kernel.md#reproduction) |
| Burrau’s escape and ellipse estimates | [Two additional statements](../BurrauTiming.lean) using the same 82 blocks | [Check the stronger bounds](Kernel.md#the-escape-speed-and-two-unit-windows) |
| Where will the surviving pair be in its orbit? | [3–4–5 dates](../forecasts/EphemResult.lean), [all 2,158 turns](../forecasts/DriveResult.lean) and [36–77–85 dates and turns](../forecasts/BravoResult.lean) | [Reuse both trajectory proofs](../forecasts/README.md#reproduction) |
| When do six fixed comparisons detect escape? | [Four statements for the two triangles and nearby launches](../Observations.lean) | [Reuse both builds](Detection.md#check-the-observation-times) |
| Which orbit do the remaining bodies approach? | [Four orbit statements](../Orbits.lean#L19) | [Check both families](Kepler.md#reproduction) |
| What do observers on the three bodies measure? | [Four statements on speed intervals](../Orbits.lean#L47) | [Definitions and proof](Speeds.md) |
| Can a distance decrease during a permanent escape? | [Four statements on reversals](../Orbits.lean#L66) | [Proof](Reversals.md) and [audit](AuditReversals.md) |
| Can we recover energy and the periodic separation in both right triangles? | [Four statements using the two completed calculations](../Readings.lean#L17) | [Reproduction](EnergyRecord.md#check-in-lean) |
| Can we identify the three masses with only the total known? | [Two exact triangles and two neighborhoods](../Readings.lean#L41) with known gravity | [Assumptions](Weigh.md) and [reproduction](EnergyRecord.md#check-in-lean) |

## Escape and the remaining pair

See the [two general tests](Escape.md) and their [library audit](AuditDeparture.md). The [converse and the six comparisons](Detection.md) have a [separate audit](AuditRecognition.md). See [the time bounds](AuditObservation.md) for the two examples.

[Searching from the launch](Detector.md) and the [estimates for every recognized orbit](PairEnergy.md) are included in the [library audit](AuditDetector.md). Run the [examples](Detector.md#what-the-kernel-checks) separately.

[The limiting orbit](Kepler.md) and the [search allowing collisions](Ejection.md) have a [joint audit](AuditAsymptote.md). The [collinear example](Ejection.md#infinitely-many-collisions) has a [separate set of library proofs](AuditRecurrent.md).

The [search at all energy signs](Bounded.md), [two diameter readings](Bounded.md#two-measurements-without-naming-the-escaping-body) and [one optimal distance cutoff](Work.md) share [an audit](AuditWork.md). The kernel evaluates [three exact launches](../ThreeBody/SpaceFlyoutLiterals.lean#L63), one at each energy sign.

[Periodic limits and the timing of close passes](Radial.md), [a collision threshold](Axis.md) and [limits on prediction from a velocity program](Names.md) share an [audit](AuditAxis.md).

## Near misses, collision velocities and probability

[Infinitely many near misses](NearMisses.md) and [the angle test for collision avoidance](Torque.md) share an [audit](AuditTorque.md).

[Computing the unique sideways velocity](Tuning.md) links the [sensitivity and accuracy proofs](AuditTuning.md) to [fourteen examples](../KickRun.lean).

[More precision from the starting data](Wave.md) connects the [success theorem](../ThreeBody/SpaceFlyoutWaveRun.lean#L43), the [polynomial checks](AuditWave.md) and [30 comparisons](../checks/shooting/README.md#reproducing-the-checks).

[How a small change in velocity affects the closest approach](Sensitivity.md) links [the physical statement](../ThreeBody/SpatialSmoothPhysical.lean#L28), [the scaling law](../ThreeBody/SpatialSmoothParabola.lean#L43) and [the derivative proof](AuditSensitivity.md).

[Prescribing a gap](Aiming.md) covers [both exact answers](../ThreeBody/SpaceFlyoutPeriInverse.lean#L66), [the ranges for both velocities](../ThreeBody/SpaceFlyoutPeriBox.lean#L44), [the program](../WaveBand.lean) and [all 107 proofs](AuditAiming.md).

[Spacing of collision velocities](Spacing.md) covers [two different distance laws](../ThreeBody/SpatialSpacingResults.lean#L26), the [limits at rational velocities](../ThreeBody/SpatialSpacingCluster.lean#L53) and [all 76 proofs](AuditSpacing.md).

[Probability of a close pass](Chance.md) links [the physical event](../ThreeBody/SpatialTubeEncounter.lean#L24), the [cube root law](../ThreeBody/SpatialTubeLaw.lean#L42) and [all 65 proofs](AuditChance.md).

[Which pass comes closest](Closest.md) covers the [classification by velocity](../ThreeBody/SpaceFlyoutStepsReport.lean#L29), [the best clearance between collisions](../ThreeBody/SpaceFlyoutStepsResult.lean#L27) and [all 88 proofs](AuditClosest.md).

[The wait for a close approach](Waiting.md) covers [a strict deadline in physical time](../ThreeBody/SpatialWaitBefore.lean#L21), [the joint statement for counts and time](../ThreeBody/SpatialWaitRecord.lean#L28) and [all 80 proofs](AuditWaiting.md).

[The order-five prediction](Boxes.md) covers [the closest time](../ThreeBody/WaveFiveDates.lean#L30), [the number of collision velocities](../ThreeBody/WaveFiveCount.lean#L31), [the finite probability bound](../ThreeBody/WaveFiveResults.lean#L24) and [all 309 declarations](AuditBoxes.md).

[Biased sampling](Sampling.md) covers [the exact criterion](../ThreeBody/SpatialWeightCriterion.lean#L40), [agreement for all conditional events](../ThreeBody/SpatialWeightUniform.lean#L50), [the fourth-root example](../ThreeBody/SpatialWeightFourth.lean#L46) and [all 86 proofs](AuditSampling.md).

[The timing forecast](Windows.md) connects [the short-window estimate](../ThreeBody/SpatialProfileUniform.lean#L26) to [actual closest times](../ThreeBody/SpatialProfileClosest.lean#L38) and [the √3 ratio](../ThreeBody/SpatialProfileQuarter.lean#L28). [All 72 proofs](AuditWindows.md) lead to [the two launch families](../ThreeBody/SpatialProfileResults.lean#L23).

[The 22 collision velocities](Precision.md) and [21 ties](../ThreeBody/WaveSevenResults.lean#L25) have [explicit locations with error bounds](../ThreeBody/WaveSevenResults.lean#L33). See [the rational reader](../ThreeBody/WaveSevenUse.lean#L24), [a reading that requires both candidates](../ThreeBody/SpatialNoiseResults.lean#L32) and [the sharp effect of velocity errors on the chance of collision](Risk.md). [Run these checks](../checks/moments/README.md).

## Long-term motion and what we can observe

[Which escaping systems keep colliding?](Recurrence.md) Start with [the symmetry test](../ThreeBody/SpaceFlyoutCoulombCheck.lean#L30) and [its physical equivalence](../ThreeBody/SpaceFlyoutCoulombInfinite.lean#L38). [The long-range argument](LongRange.md) explains why the symmetry is necessary. [The fixed-energy perturbation](../ThreeBody/SpatialKickRelease.lean#L63) preserves both momenta. [Browse the audit](AuditRecurrence.md).

[Final motion from one scalar measurement](FinalMotion.md) compares [two independent definitions](../ThreeBody/SpaceFlyoutCoulombReadout.lean#L41) and proves [their equivalence and uniqueness](../ThreeBody/SpaceFlyoutCoulombReadout.lean#L105). [Nonnegative energy and repeated collisions](LateReturns.md) covers [a program that recognizes arbitrarily late collisions](../ThreeBody/SpaceFlyoutCoulombScreen.lean#L99). [Review the audit](AuditFinalMotion.md).

[Whole-number readings](SizeSamples.md) and [energy and separation from two intervals](EnergyRecord.md) share an [audit](AuditSizeSamples.md). See the [rounding theorem](../ThreeBody/SpaceFlyoutCoulombCadence.lean#L78), the [energy criterion](../ThreeBody/SpaceFlyoutCoulombScalarRead.lean#L91) and the [recurrent collision example](../ThreeBody/SpaceFlyoutCoulombEchoCases.lean#L60).

[One finite list of derivatives](FiniteRecord.md) determines the whole size record and all collision dates. Inspect [the theorem at launch](../ThreeBody/SpatialSignalLaunch.lean#L28), [its version in terms of starting data](../ThreeBody/SpatialSignalLaunch.lean#L43), [the conclusions](../ThreeBody/SpatialSignalOutcomes.lean#L25) and [the audit](AuditFiniteRecord.md).

[A limiting orbit for slow escape](SlowPair.md) and [mass recovery](Weigh.md) share an [audit](AuditSlowPair.md). See [the periodic limit](../ThreeBody/SpaceFlyoutCoulombOrbitPrediction.lean#L79), [the competing systems](../ThreeBody/SpaceFlyoutCoulombOrbitIdentify.lean#L45) and [the finite derivative test](../ThreeBody/SpatialSignalWeigh.lean#L36).

[Five derivatives of each distance](SideRecord.md) are sufficient and sometimes necessary. [The audit](AuditSideRecord.md) includes the rational comparison program and its examples.

[Weighing three bodies at release](SixReadings.md) includes a rational solver, a test for impossible readings and both right triangles. [Audit](AuditSixReadings.md)

[Masses, energy and angular momentum from contacts](ImpactRecord.md) includes two physical examples. [Audit](AuditImpactRecord.md)

[The motion from three distances](SameMotion.md) gives a sharp planar test and identifies the only case that leaves two inequivalent motions. [Audit](AuditSameMotion.md)

[Recovering the masses and motion from the size graph](LateWeights.md) explains what one contact and repeated encounters tell us separately. [Audit](AuditLateWeights.md)

[The whole orbit for any positive masses](OneGraph.md) covers a recurrent colliding pair during escape. In one example, any single future contact suffices. [Audit](AuditOneGraph.md)

## How much a single collision reveals

[One collision of unequal partners](AxialContact.md) explains when eight readings suffice and why the first seven can agree for two different motions. [Audit](AuditAxialContact.md)

[The sharp mass-ratio limit](AxialThreshold.md) identifies the largest ratio that covers every mass split. Two escaping motions can give the same eight readings above it. [Audit](AuditAxialThreshold.md)

[One collision at any angle](AnyContact.md) determines the initial conditions and the entire orbit for given masses, gravity and energy. [Audit](AuditAnyContact.md)

[Sharp observation orders](SharpOrders.md) include order 16 at fixed masses and energy and the 12 or 14 rule on the axis. [Audit](AuditSharpOrders.md)

[Counting the possible orbits](TwoOrbits.md) gives an upper bound of two for unknown masses with energy and angular momentum given. The matching examples can both escape. [Audit](AuditTwoOrbits.md)

[The angle test](AngleTest.md) gives an exact condition for order 17 to separate two different orbits with the same energy, angular momentum magnitude and order-16 record. It uses six graph coefficients.

[Which collision records are physically possible?](CollisionData.md) The [test](../ThreeBody/SpatialLiftCriterion.lean#L81) works through order 20. The [example](../ThreeBody/SpatialLiftCount.lean#L81) gives exactly two orbits through 19 and one each at 20.

[Sharp orders for a changing squared cosine](SharpAngles.md) are 17 in general and 15 at or above one third. [With equal colliding partners](../ThreeBody/SpatialSplitEqual.lean#L67) fixed masses and gravity suffice to recover the energy by 12 or 14, and the orbit by 16.

[One finite comparison at any time](AllOrders.md) covers [all size graphs](../ThreeBody/SpatialAllRowsUniform.lean#L72). At a collision [the eleven-variable test at any order](../ThreeBody/SpatialAllRowsFits.lean#L109) extends to [infinite lists](../ThreeBody/SpatialAllRowsConsistent.lean#L69). [An example with three unit masses](../ThreeBody/SpatialAllRowsExample.lean#L90) identifies the orbit through order 15.

[Two mass triples agree through order 23](LongMatch.md). [The physical statement](../ThreeBody/SpaceFlyoutCoulombImpactProgBoxExact.lean#L63) uses ordinary launches. [The count](../ThreeBody/SpaceFlyoutCoulombImpactProgBoxWitness.lean#L77) uses the shared energy and angular momentum magnitude. [The noise theorem](../ThreeBody/SpatialLongMatchExamples.lean#L51) covers both examples and resolves equality at the precision limit.

[Opposite signs of energy through order 25](HiddenEnergy.md). Check the [impossibility of a sign test](../ThreeBody/SpaceFlyoutCoulombImpactProgBoxFreeRule.lean#L65), [two physical examples](../ThreeBody/SpatialHiddenEnergyExamples.lean#L68), [general noise exponents](../ThreeBody/SpatialHiddenEnergyUniform.lean#L90) and [worst-case estimation](../ThreeBody/SpatialHiddenEnergyEstimate.lean#L79).

[How many readings are enough?](ThreeChoices.md) Check the [three physical alternatives](../ThreeBody/SpatialWindowCases.lean#L64), [decision equivalence](../ThreeBody/SpatialWindowTransfer.lean#L103) and [sharp sample counts](../ThreeBody/SpatialWindowSharpBudget.lean#L139).

[From a continuum to at most 120 orbits](FiniteOrbits.md). Check the [root count](../ThreeBody/SpatialTurningSixty.lean#L50), [flight theorem](../ThreeBody/SpatialTurningOrbits.lean#L87), [order-15 family](../ThreeBody/SpatialInfiniteCrowd.lean#L57), [sharp order](../ThreeBody/SpatialInfiniteLeast.lean#L71) and [precision for one more reading](../ThreeBody/SpatialShortThreshold.lean#L80).

[How many motions fit one record?](MoreOrbits.md) Inspect [five through 17](../ThreeBody/SpaceFlyoutCoulombImpactProgBoxClusterBatchSeventeen.lean#L51), [three through 19](../ThreeBody/SpaceFlyoutCoulombImpactProgBoxClusterBatchNineteen.lean#L51), [bounds on the maximum](../ThreeBody/SpatialTrialsWorst.lean#L59), the [two-orbit bound with masses known](../ThreeBody/SpaceFlyoutCoulombImpactAlternativesCover.lean#L54) and the [tie through 19](../ThreeBody/SpaceFlyoutCoulombImpactProgBoxClusterKnownExact.lean#L71).

[Known masses and gravity](Twenty.md). Check [order 20 for the entire orbit](../ThreeBody/SpaceFlyoutCoulombImpactKnownOrbit.lean#L59), [the sharp cutoff](../ThreeBody/SpaceFlyoutCoulombImpactKnownSharp.lean#L61), [the mass test for 16](../ThreeBody/SpaceFlyoutCoulombImpactKnownLabels.lean#L42) and [the last interval exclusion](../ThreeBody/SpaceFlyoutCoulombImpactKnownExclusion.lean#L54).

[When a collision hides a direction](FreeDirection.md). Check the [range of possible coefficients](../ThreeBody/SpatialPrefixPhysical.lean#L92), [uniqueness of the interval at order 15](../ThreeBody/SpatialPrefixUnique.lean#L84) and [the two-sign test](../ThreeBody/SpatialPrefixDichotomy.lean#L102).

[Nine measurements at a binary collision](NineNumbers.md). Check the [480-orbit bound](../ThreeBody/SpatialSparseUpper.lean#L86), [adaptive measurement lemma](../ThreeBody/SpatialDimensionAdaptive.lean#L18) and [minimum count with the date known](../ThreeBody/SpatialSimilarityLeast.lean#L90).

[Time symmetry](Reversal.md). Check the [three-coefficient test](../ThreeBody/SpatialTimeMirrorCheck.lean#L54), [the order-19 bound](../ThreeBody/SpatialTimeMirrorCheck.lean#L66), [when 17 is redundant](../ThreeBody/SpaceFlyoutCoulombImpactKnownOrders.lean#L63) and [examples at any first collision date](../ThreeBody/SpatialFixedDateSharp.lean#L52).

[Why three readings are necessary](ThreeNumbers.md). Check the [counterexamples for two odd orders](../ThreeBody/SpatialOddTestPair.lean#L67) and the [minimum against adaptive rules](../ThreeBody/SpatialSymmetryQueriesMinimum.lean#L64). For known masses see the [four motions that agree on six readings](../ThreeBody/SpatialParityDate.lean#L88) and [why a seventh coefficient can fail](../ThreeBody/SpatialParitySeventh.lean#L86). [Declaration list](AuditThreeNumbers.md).

## The effect of the three masses on the required precision

[The mass calculator](MassTest.md). Check [the real-root test](../ThreeBody/SpaceFlyoutCoulombImpactKnownArithmetic.lean#L83), [the four examples](../ThreeBody/SpaceFlyoutCoulombImpactKnownFour.lean#L61), [rational inputs](../ThreeBody/SpaceSturmOrder.lean#L54), [admissible ratios at a given first date](../ThreeBody/SpatialMassInputsExamples.lean#L51) and [the order-18 rectangle](../ThreeBody/SpatialMassInputsRectangle.lean#L64).

[Three exceptional mass ratios](ThreeRatios.md). Check [the counts](../ThreeBody/SpaceRarityThree.lean#L49), [the sharp example](../ThreeBody/SpaceRaritySharp.lean#L63), [the realized masses](../ThreeBody/SpaceRarityActual.lean#L34), [the complete rule](../ThreeBody/SpaceRarityPhase.lean#L15) and [rational inputs](../ThreeBody/SpaceRarityPhase.lean#L25). [Declaration list](AuditThreeRatios.md).

[Two polynomial signs](TwoSigns.md). Check [the degree-29 theorem](../ThreeBody/SpaceRarityExactDegree.lean#L45), [the 40-place interval](../ThreeBody/SpaceRarityDigits.lean#L20), [the executable test](../ThreeBody/SpaceRarityQuick.lean#L22), [the failure of every one-sign rule](../ThreeBody/SpaceRarityTwoSigns.lean#L30) and [the exact tradeoff](../ThreeBody/SpaceRarityPhysicalTests.lean#L86). [Declaration list](AuditTwoSigns.md).

[Mass precision](MassPrecision.md). Check the [exact error threshold](../ThreeBody/SpatialFareyRadius.lean#L72), [terminating search](../ThreeBody/SpatialFareySolver.lean#L23), [growth with denominator size](../ThreeBody/SpatialFareyGrowth.lean#L61), [all lower precisions](../ThreeBody/SpatialFareyReports.lean#L76) and [smallest-denominator witnesses](../ThreeBody/SpatialFareyWitness.lean#L24). [Declaration list](AuditMassPrecision.md).

[The lighter mass split](LightSplit.md). Start with [the four cases](../ThreeBody/SpaceRaritySplits.lean#L13), [exact counts](../ThreeBody/SpaceRaritySplitCount.lean#L18), [uniqueness](../ThreeBody/SpaceRaritySplitCount.lean#L56), [which masses occur](../ThreeBody/SpaceRaritySplitData.lean#L33) and [the effect of rounding](../ThreeBody/SpatialShareBinary.lean#L30). [Declaration list](AuditLightSplit.md).

[Direct rounding](Rounding.md). Check [two successful precisions](../ThreeBody/SpatialRoundingResolution.lean#L42), [the exact decision rule](../ThreeBody/SpatialRoundingProfile.lean#L55), [keeping previous readings](../ThreeBody/SpatialRoundingHistory.lean#L19), [the relative limit](../ThreeBody/SpatialRoundingGuarantee.lean#L50) and [arbitrarily long gaps](../ThreeBody/SpatialRoundingLong.lean#L40). [Declaration list](AuditRounding.md).

[All positive masses](Thresholds.md). Check the [first transition](../ThreeBody/SpaceRarityOnset.lean#L47), [all four orders](../ThreeBody/SpaceRarityFull.lean#L49), [one cutoff for all splits](../ThreeBody/SpaceRarityUniform.lean#L77), [integer transfers](../ThreeBody/SpatialTransferInteger.lean#L42), [precision](../ThreeBody/SpatialTransferPrecision.lean#L30) and [finite readings](../ThreeBody/SpatialTransferBoundary.lean#L41). [Declaration list](AuditThresholds.md).

[The sharp cutoff](CriticalMass.md). Check [existence](../ThreeBody/SpaceRarityOptimal.lean#L38), [uniqueness](../ThreeBody/SpaceRarityOptimal.lean#L42), [decimal bounds](../ThreeBody/SpaceRarityOptimal.lean#L50), [the interval](../ThreeBody/SpatialMassBandRule.lean#L30) and [the width and movement bounds](../ThreeBody/SpatialMassBandBounds.lean#L35). [Declaration list](AuditCriticalMass.md).

[One million units](MillionSplits.md). Check the [quadratic bound](../ThreeBody/SpatialMassProbeSupport.lean#L23), [rational certificates](../ThreeBody/SpatialMassProbeSix.lean), [four-point test](../ThreeBody/SpatialMassProbeFence.lean#L35), [the exact interval](../ThreeBody/SpatialMassProbePhysical.lean#L49) and [all three counts](../ThreeBody/SpatialMassProbeMillion.lean#L54). [Declaration list](AuditMillionSplits.md).

[Search over whole units](GridSearch.md). Check the [pivot](../ThreeBody/SpatialSplitSearchPivot.lean#L21), [binary search](../ThreeBody/SpatialSplitSearchBudget.lean#L39), [computed set](../ThreeBody/SpatialSplitSearchExact.lean#L35), [classification](../ThreeBody/SpatialSplitSearchClassify.lean#L22) and [bound of 34 tests](../ThreeBody/SpatialSplitSearchLimit.lean#L85). [Declaration list](AuditGridSearch.md).

[Algebra of the cutoff](CriticalAlgebra.md). Check the [physical identification](../ThreeBody/SpaceRarityJoinContact.lean#L45), [Galois group](../ThreeBody/SpatialGaloisCandidate.lean#L15), [degree of the share](../ThreeBody/SpaceRarityPairDegree.lean#L49), [classification](../ThreeBody/SpaceRarityPairReports.lean#L41) and [combined theorem](../ThreeBody/SpatialCriticalThreshold.lean#L58).

## Comparing launches and their outcomes

[Six numbers at a collision](SixNumbers.md). Check [the reading schedules](../ThreeBody/SpatialWeighedPlans.lean#L58), [the lower bound against adaptive queries](../ThreeBody/SpatialWeighedMinimum.lean#L90), [all 24 alternatives](../ThreeBody/SpatialTwoDozenSharp.lean#L74), [the test for a noisy size reading](../ThreeBody/SpatialSampleReliable.lean#L59) and [the five sharp exponents](../ThreeBody/SpatialSampleFive.lean#L68). [Declaration list](AuditSixNumbers.md).

[Comparing launches](OrbitTest.md) includes the rational test for motion equivalence and a single observation with error margins for a finite list of different size histories. [Audit](AuditOrbitTest.md)

[The velocity sphere](VelocitySphere.md) and [rational velocities supplied by a program](FixedData.md) share [one audit](AuditVelocitySphere.md). Check [both directions of the sphere equation](../ThreeBody/SpatialShearSphere.lean#L77), the [two exceptional launches](../ThreeBody/SpatialShearPoles.lean#L85) and [the fixed-window decision problem](../ThreeBody/SpatialShearHalting.lean#L76).

[Near triple collapse](NearCollapse.md). Check [the neighborhood bound](../ThreeBody/SpatialTripleLimitClock.lean#L48), [the example](../ThreeBody/SpatialTripleLimitExample.lean#L55), [the rational approximation guarantee](../ThreeBody/SpatialTripleLimitRep.lean#L51), [the reduction](../ThreeBody/SpatialTripleLimitDichotomy.lean#L40) and [the limit on size estimates](../ThreeBody/SpatialTripleLimitReserve.lean#L73). [Declaration list](AuditNearCollapse.md).

[Final rotation](Spin.md) includes [forward and inverse bounds](../ThreeBody/SpaceFlyoutShiftBatch.lean#L47), [a test for rounded inputs](../ThreeBody/SpaceFlyoutShiftAllow.lean#L48), [794 numerical intervals](../checks/wave/README.md) and [all 105 proofs](AuditSpin.md).

[Which launches produce a collision?](Collisions.md) Read the [classification](../ThreeBody/SpatialTuneResults.lean#L46), the [rational example](../ThreeBody/SpatialTuneExample.lean#L57) or the [supporting proofs](AuditContacts.md).

[Prescribed energy and angular momentum](Integrals.md) and [two-sided estimates from the starting gap](GapScale.md) share an [audit](AuditIntegrals.md).

[Which speeds have limits](Speeds.md#when-both-speeds-can-settle-down) and [which values recur](Speeds.md#two-checked-examples) share an [audit](AuditSpeeds.md).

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

The [clock-based proof](Seven.md#what-would-prove-that-no-encounter-was-missed) assumes a complete cover. The [physical-time test](Encounters.md) checks the original starting data directly.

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

The [measurement guide](Measurements.md) covers exact derivatives along a direct fall. The [seven-pass guide](ReadingTable.md) separates the verified polynomial model from the derivative estimates required for the physical encounter map.

| What is checked? | Lean |
| --- | --- |
| What is measured at the initial instant? | [`Trace.inertia`](../ThreeBody/MomentTrace.lean#L19), [`Trace.slope`](../ThreeBody/MomentTrace.lean#L20), [`Trace.curvature`](../ThreeBody/MomentTrace.lean#L22), [`Trace.first`](../ThreeBody/MomentTrace.lean#L25), [`Trace.second`](../ThreeBody/MomentTrace.lean#L31) |
| Can one or both derivatives identify a direct launch? | [`Trace.direct_unique`](../ThreeBody/MomentTrace.lean#L74), [`Trace.by_slope`](../ThreeBody/TraceLaunch.lean#L51), [`Trace.by_curvature`](../ThreeBody/TraceLaunch.lean#L56), [`Trace.below_threshold`](../ThreeBody/TraceLaunch.lean#L64) |
| How does the 22-input table give 91 inverse tests? | [Summaries and projection](../ThreeBody/ReadingProjection.lean#L16), [all pairs of omissions](../ThreeBody/ReadingCatalogue.lean#L26), [recovery for the stored model](../ThreeBody/ReadingForward.lean#L47) |
| What extra estimates would transfer the result to physical motion? | [Derivative bounds](../ThreeBody/ReadingTransfer.lean#L15), [transfer](../ThreeBody/ReadingTransfer.lean#L52), [one bad reading](../ThreeBody/ReadingCatalogue.lean#L75) |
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
| Which times work at alignment? | [Exact interval](../ThreeBody/DelaySufficient.lean#L72) · [Explicit early exclusion](../ThreeBody/DatedLine.lean#L76) · [Every time exactly at collision targets](../ThreeBody/DatedCollision.lean#L63) |
| Can time and energy be interchanged continuously? | [Triangle](../ThreeBody/TimeEnergy.lean#L24) · [Line](../ThreeBody/LineSchedule.lean#L43) · [Collision](../ThreeBody/TimeEnergy.lean#L56) |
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

## 24. One size cutoff for each lineup

[Statement and calculation](OneCutoff.md) · [The three curves](LineupBoundary.md) · [Full declaration list](AuditBoundary.md)

| Question | Lean proof |
|---|---|
| What happens at the limiting time? | [Maximal joint solution](../ThreeBody/EdgeSupport.lean#L45) · [Divergence of the trace](../ThreeBody/TracePole.lean#L40) |
| Does the reduction follow from gravity for arbitrary positive masses? | [Fixed axis](../ThreeBody/FallAxis.lean#L82) · [Forces](../ThreeBody/FallForce.lean#L37) · [Energy](../ThreeBody/FallMetric.lean#L82) · [Full reduction](../ThreeBody/FallFocus.lean#L51) |
| Which fall moves through a matched ratio faster? | [Nonintersection](../ThreeBody/MarkedFall.lean#L61) · [Speed order](../ThreeBody/RaySpeed.lean#L51) |
| How is a tie ruled out at the endpoint? | [Factorization](../ThreeBody/RayIdentity.lean#L20) · [First comparison](../ThreeBody/RayLead.lean#L61) · [Second comparison](../ThreeBody/RayCompare.lean#L39) · [Final order](../ThreeBody/FocusOrder.lean#L26) |
| What if a different body is in the middle? | [All permutations](../ThreeBody/LineSpacing.lean#L66) · [One intersection](../ThreeBody/OneCutoff.lean#L26) |
| Which sizes work? | [Exact cutoff](../ThreeBody/OneCutoff.lean#L56) · [Unique release below it](../ThreeBody/OneCutoff.lean#L74) |

## 25. Time and energy for every photograph

[What the limits mean](ArrivalTimes.md) · [Numerical example](OneCutoff.md#an-example-with-equal-masses)

| Question | Lean proof |
|---|---|
| How does the limiting size change? | [Continuous reciprocal](../ThreeBody/GaugeContinuity.lean#L46) · [Behavior at collision](../ThreeBody/GaugeContinuity.lean#L72) · [Scaling](../ThreeBody/LineGauge.lean#L69) |
| Which targets are possible at each energy? | [Change of units](../ThreeBody/LineRescale.lean#L80) · [The three tests](../ThreeBody/GaugeRange.lean#L26) · [Shrinking any limiting record](../ThreeBody/GaugeRange.lean#L49) |
| Which times work? | [Last admissible energy in the closure](../ThreeBody/LineDelay.lean#L48) · [Necessity](../ThreeBody/DelayNecessary.lean#L42) · [Sufficiency](../ThreeBody/DelaySufficient.lean#L63) |
| What happens when two bodies come together? | [Continuity](../ThreeBody/LineDelay.lean#L68) · [Zero delay](../ThreeBody/LineDelay.lean#L53) |
| Can I choose both the time and energy independently? | [Graph of the correspondence](../ThreeBody/LineSchedule.lean#L85) |

## 26. How a close pair changes the first lineup

[Result, proof and numerical check](ClosePair.md) · [Full declaration list](AuditPower.md)

| Question | Lean proof |
|---|---|
| Which physical motions enter the limit? | [Normalize a record](../ThreeBody/PairRecord.lean#L71) · [All initial ratios](../ThreeBody/PairParam.lean) · [All final ratios](../ThreeBody/PairInverse.lean) |
| Where do the tilt and the torque come from? | [Linear equation](../ThreeBody/FocusLinear.lean) · [The cancellation](../ThreeBody/PairTorque.lean#L41) · [Equations up to the focus](../ThreeBody/PairMotion.lean#L62) |
| What determines the power and its constant? | [Tilt at the endpoint](../ThreeBody/PowerTilt.lean#L122) · [Impulse integral](../ThreeBody/PowerPrimitive.lean) · [Gap and spacing](../ThreeBody/PairPower.lean) |
| How does the third body change the duration? | [Time correction](../ThreeBody/PowerTimeCorrection.lean#L77) · [Physical statement](../ThreeBody/PairSeries.lean#L73) |
| Do the higher terms depend on the masses? | [Uniform torque expansion](../ThreeBody/PairQuadratic.lean#L72) · [Cancellation](../ThreeBody/PairUniversal.lean#L55) · [Ninth order](../ThreeBody/PairSeries.lean#L46) |
| What can we infer from the final spacing? | [Limiting span](../ThreeBody/PairThresholds.lean#L32) · [Time infimum](../ThreeBody/PairThresholds.lean#L69) · [Exact exponents](../ThreeBody/PairExponents.lean#L62) |

## 27. A falling triangle with one distant body

[Derivation and examples](Angles.md) · [Interval calculations](../checks/verify_angles.py) · [Full declaration list](AuditAngles.md)

| Question | Lean proof |
|---|---|
| Which positions and forces enter the calculation? | [Start](../ThreeBody/TiltExample.lean#L23) · [Normalization](../ThreeBody/TiltScale.lean#L57) · [Newtonian equations](../ThreeBody/TiltLaw.lean#L30) · [Uniform force bounds](../ThreeBody/TiltSeries.lean#L80) |
| Does one estimate cover all starting angles? | [Signed root](../ThreeBody/ObliqueAll.lean#L76) · [Physical statement](../ThreeBody/TiltAll.lean#L41) · [Uniform error](../ThreeBody/TiltAll.lean#L67) |
| Which body is in the middle? | [Limiting angle](../ThreeBody/TiltOrder.lean#L83) · [Changing angles](../ThreeBody/TiltUniform.lean#L43) |
| How small is the remaining gap? | [Sixth power](../ThreeBody/TiltClock.lean#L22) · [Eighth power](../ThreeBody/TiltCritical.lean#L57) · [Perpendicular start](../ThreeBody/TiltCritical.lean#L69) |
| When does the pair collide? | [Existence](../ThreeBody/TiltExistence.lean#L53) · [Uniqueness for all masses](../ThreeBody/OrbitUniqueness.lean#L67) · [Right angle for equal pair masses](../ThreeBody/TiltSymmetry.lean#L80) |
| Does the collision angle separate the two lineups? | [Continuity](../ThreeBody/OrbitContinuity.lean#L29) · [Test on arbitrary starting triangles](../ThreeBody/OrbitDecision.lean#L69) |
| How can we compare two falls with unbounded closing speeds? | [Matching gaps](../ThreeBody/ObliqueCommonGap.lean#L23) · [Physical bounds](../ThreeBody/OrbitDistance.lean#L27) · [Agreement](../ThreeBody/OrbitComparison.lean#L34) |
| What if we aim at the predicted angle? | [Cubic correction](../ThreeBody/OrbitCubic.lean#L74) · [Twelfth power](../ThreeBody/OrbitTwelfth.lean#L22) · [Unequal pair](../ThreeBody/OrbitTwelfth.lean#L58) |
| Why do two similar triangles give very different outcomes? | [Opposite middle bodies](../ThreeBody/TiltComparison.lean#L37) · [The factor of 49](../ThreeBody/TiltComparison.lean#L76) |
| Does the third body advance or delay the first alignment? | [Time correction](../ThreeBody/ObliqueAllTime.lean#L80) · [Sign and exceptional angles](../ThreeBody/TiltClock.lean#L37) |

## 28. Almost isosceles motion for all time

[Explanation and diagram](AlmostSymmetric.md) · [Original question](References.md#almost-isosceles-motion) · [Full declaration list](AuditEscape.md)

| What to check | Lean |
| --- | --- |
| Which equation and quantifiers answer Question 3? | [Physical conditions](../ThreeBody/EscapeBodies.lean#L26) · [Existence](../ThreeBody/EscapeExample.lean#L25) · [No tolerance forces symmetry](../ThreeBody/EscapeExample.lean#L45) |
| Does the sphere record exactly the right shapes? | [Similarity](../ThreeBody/EscapeSimilarity.lean#L91) · [All three circles](../ThreeBody/EscapeSides.lean#L70) · [Spherical distance](../ThreeBody/EscapeCircle.lean#L16) |
| Why is there room to change the initial triangle? | [Reference flight](../ThreeBody/EscapeHeight.lean#L49) · [Open set](../ThreeBody/FlyZone.lean#L66) |
| Can a collision occur arbitrarily far along the orbit? | [Dimension](../ThreeBody/EscapeSeven.lean#L25) · [Zero volume](../ThreeBody/FlyCollision.lean#L77) · [Every finite time](../ThreeBody/FlyAvoid.lean#L45) |
| Does the solution extend in physical time? | [Escape](../ThreeBody/FlyBox.lean#L76) · [Lower bound on time](../ThreeBody/FlyGrowth.lean#L44) · [Inverse clock](../ThreeBody/FlyPhysicalTime.lean#L43) |
| Where do the physical bodies reappear? | [Both relative equations](../ThreeBody/FlyJacobi.lean#L18) · [All three bodies](../ThreeBody/EscapePhysical.lean#L19) · [Both limits](../ThreeBody/EscapeShapeTail.lean#L79) |
| Does any freedom remain at fixed energy? | [Family theorem](../ThreeBody/EscapeFamily.lean#L37) · [Open neighborhood](../ThreeBody/EscapeFamily.lean#L16) · [Starting shapes](../ThreeBody/EscapeFamily.lean#L22) |
| Can the pair come arbitrarily close? | [Change in angular momentum](../ThreeBody/FlyTorque.lean#L65) · [Two nearby motions](../ThreeBody/FlyRetain.lean#L32) · [Positive minimum separation](../ThreeBody/FlyBlock.lean#L61) |
| Does the third body escape with positive speed? | [Velocity limits](../ThreeBody/FlyLimit.lean#L15) · [Physical units](../ThreeBody/EscapeOpenFast.lean#L22) |

## 29. Following arbitrary motion in space through two-body collisions

[Proof guide and diagram](Spatial.md) · [All declarations](AuditSpace.md) · [Background](References.md#continuing-through-two-body-collisions)

| Question | Lean source |
| --- | --- |
| What does a physical flight have to satisfy? | [Contact conditions](../ThreeBody/SpatialFlight.lean#L18) · [Equations and domain](../ThreeBody/SpatialFlight.lean#L26) |
| How general is the starting data? | [Masses](../ThreeBody/Masses.lean) · [Ordinary start](../ThreeBody/SpaceLift.lean#L25) · [Choice of coordinates](../ThreeBody/SpatialChoice.lean#L75) |
| Can the auxiliary motion or clock break down? | [Completeness](../ThreeBody/SpatialGlobal.lean#L37) · [Strict increase](../ThreeBody/SpatialClock.lean#L54) · [Clock advance](../ThreeBody/SpatialGain.lean#L29) |
| Why does a finite endpoint mean total collapse? | [Close pairs](../ThreeBody/SpatialOutside.lean#L25) · [Growth bound](../ThreeBody/SpatialTrap.lean#L18) · [Limit](../ThreeBody/SpatialCollapse.lean#L76) · [Physical endpoints](../ThreeBody/SpatialEnds.lean#L48) |
| Does every physical path have a lift? | [Physical to centered](../ThreeBody/SpatialRelative.lean#L65) · [One ordinary stretch](../ThreeBody/SpatialOrdinary.lean#L60) · [Joining the two sides](../ThreeBody/SpatialJoin.lean#L33) · [Whole interval](../ThreeBody/SpatialTrace.lean#L61) |
| Can the motion start at contact? | [Pair 12](../ThreeBody/SpatialBinaryStart.lean#L27) · [Pair 23](../ThreeBody/SpatialBinaryStart.lean#L43) · [Pair 31](../ThreeBody/SpatialBinaryStart.lean#L59) |
| What happens to the velocities? | [Gap limit](../ThreeBody/SpatialContactLaw.lean#L16) · [No finite derivative](../ThreeBody/SpatialContactLaw.lean#L29) · [Third body](../ThreeBody/SpatialBinary.lean#L25) |
| Where is the final statement in physical time? | [Maximal flight](../ThreeBody/Spatial.lean#L18) · [Existence](../ThreeBody/Spatial.lean#L35) · [Uniqueness](../ThreeBody/Spatial.lean#L40) · [Zero angular momentum at a finite end](../ThreeBody/Spatial.lean#L46) |

## 30. One series for the whole flight

[Read the derivation](Series.md) · [All audited steps](AuditSeries.md) · [Reproduce the tests](../checks/README.md#finding-positions-from-one-series)

| Question | Lean declarations |
| --- | --- |
| How are the starting data chosen? | [Choice of coordinates](../ThreeBody/SpatialSeeds.lean#L58) · [Initial state](../ThreeBody/SpatialPrepare.lean#L47) · [Coefficients](../ThreeBody/SpatialRead.lean#L20) |
| What guarantees convergence? | [Range of the clock](../ThreeBody/SpatialAll.lean#L50) · [Complex extension](../ThreeBody/SpaceExplicit.lean#L16) · [Disk](../ThreeBody/SpatialTaylor.lean#L52) · [Remainder](../ThreeBody/SpatialFormula.lean#L66) |
| How do we get the next term? | [Finite interpolation](../ThreeBody/SpaceFieldSamples.lean#L64) · [Recurrence](../ThreeBody/SpaceSeriesTerm.lean#L43) |
| Does it give the right physical path? | [Definition](../ThreeBody/SpatialFormula.lean#L20) · [Series theorem](../ThreeBody/SpatialFormula.lean#L50) · [Same flight](../ThreeBody/SpatialFormula.lean#L58) |
| What does a finite check establish? | [Test](../ThreeBody/SpaceCertificate.lean#L50) · [Target time](../ThreeBody/SpaceCertRange.lean#L42) · [Position error](../ThreeBody/SpatialForecast.lean#L24) · [Converse](../ThreeBody/SpatialForecast.lean#L62) |
| When can we choose any real time? | [Nonzero angular momentum](../ThreeBody/SpatialForecast.lean#L78) |
| Can we change the series center? | [Same interval](../ThreeBody/SpatialRebase.lean#L41) · [Position error](../ThreeBody/SpatialRebase.lean#L57) · [Return to the starting state](../ThreeBody/SpatialRebase.lean#L67) |
| Are there exact collision examples? | [Pair 12](../ThreeBody/SpatialCaseProof.lean#L42) · [Pair 23](../ThreeBody/SpatialCaseProof.lean#L60) · [Pair 31](../ThreeBody/SpatialCaseProof.lean#L78) |

## 31. The search for a time

[How the search works](Search.md) · [All audited steps](AuditSearch.md) · [Reproduce the tests](../checks/README.md#checking-a-rational-forecast)

| Question | Lean declarations |
| --- | --- |
| Which approximations are required? | [Time and coefficients](../ThreeBody/SpaceSearch.lean#L29) · [Two mass fractions](../ThreeBody/SpaceSearchProduce.lean#L20) |
| What can the final record certify? | [Finite data](../ThreeBody/SpaceSearchPacket.lean#L16) · [Input accuracy](../ThreeBody/SpaceSearchPacket.lean#L34) · [Verification](../ThreeBody/SpaceSearchPacket.lean#L53) · [Physical positions](../ThreeBody/SpatialPacket.lean#L29) |
| How is the interval chosen? | [Clock comparison](../ThreeBody/SpaceSearchHorner.lean#L46) · [Halving](../ThreeBody/SpaceSearchHalve.lean#L23) · [Search](../ThreeBody/SpaceSearchStage.lean#L34) |
| Why does the method succeed at a collision? | [Convergence](../ThreeBody/SpaceSearchConverge.lean#L68) · [Eventual success](../ThreeBody/SpaceSearchStage.lean#L97) |
| What does a budget limit change? | [Bounded routine](../ThreeBody/SpaceSearchBounded.lean#L25) · [Equivalence](../ThreeBody/SpaceSearchBounded.lean#L80) · [Unbounded routine](../ThreeBody/SpaceSearchFast.lean#L40) |
| What is the exact range of successful queries? | [Longest flight](../ThreeBody/SpatialPacket.lean#L68) · [Returned answer](../ThreeBody/SpatialPacket.lean#L74) |
| Do the executable interpolation weights agree with the definition? | [Single weight](../ThreeBody/SpaceWeight.lean#L33) · [Whole table](../ThreeBody/SpaceWeight.lean#L44) |

## 32. Moving the center

[Error and cost](Steps.md) · [All audited steps](AuditSteps.md) · [Reproduce the calculations](../checks/README.md#moving-the-center)

| Question | Lean declarations |
| --- | --- |
| What counts as a rounded calculation? | [Finite step](../ThreeBody/SpatialSmall.lean#L46) · [Initial and local errors](../ThreeBody/SpatialChain.lean#L32) |
| Can the next step start from a rounded state? | [Correction](../ThreeBody/SpatialShrink.lean#L52) · [Bounded solution](../ThreeBody/SpatialBallFlow.lean#L26) · [Effect on the error](../ThreeBody/SpaceTightNorm.lean#L58) |
| How does the error grow? | [Polynomial variation](../ThreeBody/SpaceFieldLip.lean#L42) · [One step](../ThreeBody/SpaceTightLocal.lean#L16) · [All steps](../ThreeBody/SpaceTightChain.lean#L41) |
| Does the comparison use the same instant? | [Clock equality](../ThreeBody/SpatialCost.lean#L25) · [Geometric threshold](../ThreeBody/SpaceTightCost.lean#L32) · [Both budgets](../ThreeBody/SpaceTightCost.lean#L51) |
| Can this recover physical positions? | [Two endpoint tests](../ThreeBody/SpatialBracket.lean#L23) · [Rounded answer](../ThreeBody/SpatialRoute.lean#L69) · [All allowed roundings](../ThreeBody/SpatialAdaptive.lean#L29) · [Physical result](../ThreeBody/SpatialAdaptive.lean#L73) · [Range of queries](../ThreeBody/SpatialAdaptive.lean#L86) |

## 33. From physical time to the solver’s clock

[The two clocks](Horizon.md) · [All audited steps](AuditHorizon.md) · [Numerical example](../checks/README.md#bounding-the-second-clock)

| Question | Lean declarations |
| --- | --- |
| Why does angular momentum still matter at a collision? | [Radial and rotational parts](../ThreeBody/SpatialSpinGap.lean#L49) · [Conservation](../ThreeBody/SpatialReserve.lean#L25) · [Energy inequality](../ThreeBody/SpatialReserve.lean#L44) |
| Can the whole system become arbitrarily small in a fixed time? | [Monotone ratio](../ThreeBody/SpatialRatio.lean#L28) · [Last entry](../ThreeBody/SpatialRatio.lean#L52) · [Inertia](../ThreeBody/SpatialHorizonFloor.lean#L43) · [Perimeter](../ThreeBody/SpatialHorizonFloor.lean#L61) |
| How do we handle repeated visits? | [Momentum](../ThreeBody/SpatialMomentum.lean#L80) · [Size](../ThreeBody/SpatialCeiling.lean#L53) · [At a collision](../ThreeBody/SpatialCap.lean#L35) · [Both directions](../ThreeBody/SpatialProtection.lean#L41) |
| How much physical time passes? | [Local estimate](../ThreeBody/SpaceMeterCubic.lean#L52) · [Both sides](../ThreeBody/SpaceMeterInverse.lean#L55) · [Long interval](../ThreeBody/SpaceMeterLong.lean#L38) |
| How far can we have to go in the second clock? | [Explicit upper bound](../ThreeBody/SpatialHours.lean#L25) · [Initial data only](../ThreeBody/SpatialHours.lean#L59) |

## 34. A position budget from the starting data

[The guarantee](Plan.md) · [All audited steps](AuditPlan.md) · [Numerical check](../checks/README.md#evaluating-the-position-budget)

| Question | Lean proof |
| --- | --- |
| What determines the number of steps and the precision? | [Budget](../ThreeBody/SpatialInitialBudget.lean#L26) · [Sufficient precision](../ThreeBody/SpatialAllowance.lean#L48) · [Initial conditions](../ThreeBody/SpatialInitialBudget.lean#L64) |
| Could a rounded reading give an ambiguous result at every trial? | [Overlapping intervals](../ThreeBody/SpatialMesh.lean#L30) · [Strict margins](../ThreeBody/SpatialDecisive.lean#L21) |
| Which position does the answer approximate? | [Any successful reading](../ThreeBody/SpatialFiniteAnswer.lean#L28) · [Guaranteed success](../ThreeBody/SpatialFiniteAnswer.lean#L61) |
| How many complete series terms suffice? | [Counting both endpoints](../ThreeBody/SpatialTotalTerms.lean#L49) |
| Does the proof apply to the seven-pass input? | [Nonzero velocity multipliers](../ThreeBody/SpatialSevenForecast.lean#L44) · [Original velocities at time 12](../ThreeBody/SpatialSevenForecast.lean#L53) |

## 35. Computing the coefficients

[Explanation](Arithmetic.md) · [All audited steps](AuditArithmetic.md) · [Exact comparison](../checks/README.md#computing-coefficients-in-lean)

| Question | Lean proof |
| --- | --- |
| What must a number system guarantee? | [Four operations](../ThreeBody/SpaceArithData.lean#L21) · [Parameters](../ThreeBody/SpaceArithData.lean#L37) |
| How are the equations evaluated? | [Field](../ThreeBody/SpaceArithField.lean#L86) · [Interpolated coefficient](../ThreeBody/SpaceArithNodes.lean#L38) |
| Does the executable table match the formula? | [Stored coefficients](../ThreeBody/SpaceArithTable.lean#L58) · [Horner evaluation](../ThreeBody/SpaceArithTable.lean#L63) |
| When can we change the representation? | [Four identities](../ThreeBody/SpaceArithMap.lean#L15) · [Before or after tabulation](../ThreeBody/SpaceArithTable.lean#L40) |
| What if all the inputs are fractions? | [Exact arithmetic](../ThreeBody/SpaceArithRat.lean#L34) |

## 36. From starting rows to positions

[The program](Dyadic.md) · [Every audited step](AuditDyadic.md) · [Twelve forecasts](../checks/README.md#searching-from-transformed-inputs)

| Question | Lean proof |
| --- | --- |
| What do the starting numbers mean? | [Physical inputs](../ThreeBody/SpatialDirectProgram.lean#L38) · [Executable request](../ThreeBody/SpatialDirectProgram.lean#L28) |
| Are the rounded coefficients accurate enough? | [Integer arithmetic](../ThreeBody/SpatialProduct.lean#L83) · [Simultaneous convergence](../ThreeBody/SpatialCompute.lean#L42) · [Returned rows](../ThreeBody/SpatialReadout.lean#L61) |
| What justifies the faster calculation? | [Verified instructions](../ThreeBody/SpaceArithCircuitProposal.lean#L65) · [Series multiplication](../ThreeBody/SpaceArithCircuitConvolution.lean#L36) · [Table theorem](../ThreeBody/SpaceArithCircuitTable.lean#L56) |
| Can we use a new table at each level? | [Supplying the rows](../ThreeBody/SpatialBatch.lean#L64) · [One table per level](../ThreeBody/SpaceSearchTry.lean#L63) |
| When does the program succeed? | [Increasing the level limit](../ThreeBody/SpatialDirectCertificate.lean#L39) · [Unbounded search](../ThreeBody/SpatialDirectCertificate.lean#L46) · [Physical positions](../ThreeBody/SpatialDirectCertificate.lean#L57) |

## 37. From masses, positions and velocities

[The guarantee](Cartesian.md) · [All audited steps](AuditCartesian.md) · [Run the calculation](../checks/README.md#forecasting-from-positions-and-velocities)

| Question | Lean proof |
| --- | --- |
| What happens on ordinary rational input? | [Automatic calculation](../ThreeBody/SpatialSpinTest.lean#L38) · [Main guarantee](../ThreeBody/SpatialInputProgram.lean#L59) · [Finite limits](../ThreeBody/SpatialLimited.lean#L25) |
| Does the test detect every nonzero angular momentum? | [Three-axis criterion](../ThreeBody/SpatialSpinCriterion.lean#L46) |
| Which other inputs are supported? | [Rational approximations](../ThreeBody/SpatialCauchy.lean#L38) · [Entire physical time interval](../ThreeBody/SpatialFullReturn.lean#L18) · [Unlimited search](../ThreeBody/SpatialFullReturn.lean#L44) |
| How are the coordinates and starting state selected? | [Three valid charts](../ThreeBody/SpatialSamples.lean#L31) · [Starting row](../ThreeBody/SpatialStageInput.lean#L59) · [All request fields](../ThreeBody/SpatialStageInput.lean#L72) |
| Can the answer include the center of mass? | [Translation error](../ThreeBody/SpatialAbsolute.lean#L56) · [Combined error](../ThreeBody/SpatialCartesian.lean#L43) |
| Does the automatic program cover the seven-pass data? | [Time 12 to one millionth](../ThreeBody/SpatialSevenProgram.lean#L64) · [A whole family of starting velocities](../ThreeBody/SpatialSevenProgram.lean#L52) |

## 38. Many times from one calculation

[The guarantee](Reuse.md) · [All audited steps](AuditReuse.md) · [Reproduce the counts](../checks/README.md#reusing-the-series)

| Question | Lean proof |
| --- | --- |
| How many times can one table answer? | [All times in a window](../ThreeBody/SpaceSharedFast.lean#L62) · [The seven-pass example](../ThreeBody/SpaceSharedFast.lean#L73) · [Executable from rational data](../ThreeBody/SpaceSharedAll.lean#L50) |
| Why are four intervals enough? | [Uncertain comparisons](../ThreeBody/SpaceSharedCut.lean#L76) · [Four candidates](../ThreeBody/SpaceSharedFour.lean#L69) · [One must work](../ThreeBody/SpaceSharedWindow.lean#L33) |
| What if I try a smaller table? | [Correctness for any successful query](../ThreeBody/SpaceSharedCartesian.lean#L62) |
| What does the count measure? | [Term budgets](../ThreeBody/SpaceSharedCount.lean#L28) · [Comparisons](../ThreeBody/SpaceSharedQuery.lean#L37) · [Scalar recurrence](../ThreeBody/SpaceArithCircuitPrice.lean#L60) |

## 39. A program for multiple times

[The calculation](Reuse.md#running-a-smaller-table) · [All audited steps](AuditWindow.md) · [Run the tests](../checks/README.md#many-times-in-one-run)

| Question | Lean proof |
| --- | --- |
| How much work does the program record? | [Shared first series](../ThreeBody/SpaceSharedJoint.lean#L87) · [Price of retries](../ThreeBody/SpaceSharedFull.lean#L43) · [Scalar count](../ThreeBody/SpaceSharedBatch.lean#L99) |
| Can it compare times without reading all 26 numbers? | [Same four candidates](../ThreeBody/SpaceSharedClock.lean#L68) |
| Does it find the positions? | [Any successful query](../ThreeBody/SpaceSharedBatch.lean#L79) · [All queries in the prescribed window](../ThreeBody/SpaceSharedFull.lean#L71) |
| What about the shorter printed fractions? | [Error from rounding](../ThreeBody/SpatialWindowOutput.lean#L40) · [Final guarantee](../ThreeBody/SpatialWindowShort.lean#L32) · [Plan for the window](../ThreeBody/SpatialWindowShort.lean#L54) |

## 40. Checking a time before running the forecast

[Explanation](Safety.md) · [All audited steps](AuditSafety.md) · [Try the test](../checks/README.md#checking-a-time-before-running-the-forecast)

| Question | Lean proof |
| --- | --- |
| How small could the whole system get? | [Quadratic bound in both directions](../ThreeBody/SpatialInertiaParabola.lean#L71) · [Minimum over the interval](../ThreeBody/SpatialInertiaMinimum.lean#L74) |
| Why must the motion last long enough? | [Clock argument](../ThreeBody/SpatialClockWindow.lean#L31) · [Using a size bound](../ThreeBody/SpatialSizeDeadline.lean#L51) |
| Is the arithmetic exact? | [Critical coefficient](../ThreeBody/SpatialQuadraticTest.lean#L72) · [Signs at arbitrary distinct positions](../ThreeBody/SpatialEnergyComparison.lean#L19) · [Equivalence of the program and the inequality](../ThreeBody/SpatialExactWindow.lean#L60) |
| How much of the other time direction has to be safe? | [One direction is enough](../ThreeBody/SpatialDirectional.lean#L62) · [Every rational time in that interval](../ThreeBody/SpatialExactWindow.lean#L79) |
| What does the certified mode promise? | [When it returns an answer](../ThreeBody/SpatialCertifiedTime.lean#L44) · [Physical error bound](../ThreeBody/SpatialCertifiedTime.lean#L49) |
| Can I see a case with no angular momentum? | [Three bodies at rest on a line](../ThreeBody/SpatialWindowExample.lean#L15) · [An interval of guaranteed queries](../ThreeBody/SpatialWindowExample.lean#L30) |

## 41. Recovering a known collision

[Explanation](Impact.md) · [All audited steps](AuditImpact.md) · [Check the inputs](../checks/README.md#reconstructing-a-collision)

| Question | Lean proof |
| --- | --- |
| Which bodies collide? | [Pair 1–2](../ThreeBody/SpaceReadModels.lean#L64) · [Pair 2–3](../ThreeBody/SpaceReadModels.lean#L79) · [Pair 3–1](../ThreeBody/SpaceReadModels.lean#L94) |
| Are all three bodies initially apart? | [Isolated contact](../ThreeBody/SpaceReadIsolation.lean#L69) · [Allowed offsets](../ThreeBody/SpaceReadOffset.lean#L46) |
| Do ordinary positions and velocities recover the same motion? | [Coordinates](../ThreeBody/SpaceReadPhysical.lean#L30) · [Speeds](../ThreeBody/SpaceReadPhysical.lean#L60) · [Impact time](../ThreeBody/SpaceReadOrdinary.lean#L76) |
| What does the solver guarantee? | [Inputs and output](../ThreeBody/SpaceReadProgram.lean#L36) · [Unlimited solver](../ThreeBody/SpaceReadOffset.lean#L70) · [Bounded search](../ThreeBody/SpaceReadOffset.lean#L76) |

## 42. Bounded searches for the impact positions

[Six tests](Impact.md#returning-to-contact) · [All audited steps](AuditRecovery.md) · [Reproduce them](../checks/README.md#reconstructing-a-collision)

| Question | Lean proof |
| --- | --- |
| Does the solver check the precision and time bracket? | [Coefficients](../ThreeBody/SpaceReadTrial.lean#L33) · [Time and position test](../ThreeBody/SpaceReadTrial.lean#L54) |
| Can a stored value change a starting coordinate? | [Same real value](../ThreeBody/SpaceReadPrime.lean#L25) · [Same motion](../ThreeBody/SpaceReadPrime.lean#L69) |
| How do we know the returned positions are correct? | [General search](../ThreeBody/SpaceReadPrime.lean#L80) · [Contact](../ThreeBody/SpaceReadPrime.lean#L88) |

## 43. Passing through contact with a shared table

[Explanation](Crossing.md) · [All audited steps](AuditCrossing.md) · [Test the rounded answers](../checks/README.md#crossing-a-collision)

| Question | Lean proof |
| --- | --- |
| What happens to the error when the clock has a different starting value? | [Shifted queries](../ThreeBody/SpaceSharedShift.lean#L55) · [Moving the center](../ThreeBody/SpaceSharedTravel.lean#L55) · [Return trip](../ThreeBody/SpaceSharedAlong.lean#L65) |
| Does the trip start with all three bodies apart? | [Error at the starting point](../ThreeBody/SpaceReadTravel.lean#L40) · [Isolation for up to 21 steps](../ThreeBody/SpaceReadTravel.lean#L64) |
| Are both parts of the calculation counted? | [Preparation and return](../ThreeBody/SpaceReadCross.lean#L51) |
| Do the rounded positions still meet the tolerance? | [Any successful reading](../ThreeBody/SpaceReadShort.lean#L36) · [Exact impact time](../ThreeBody/SpaceReadShort.lean#L44) · [Fresh Cartesian inputs](../ThreeBody/SpaceReadShort.lean#L51) |

## 44. Earliest possible triple collision at negative energy

[Explanation and examples](RadialTime.md) · [All audited steps](AuditRadialTime.md) · [Independent checks](../checks/README.md#checking-the-radial-time)

| Question | Lean proof |
| --- | --- |
| What is the complete theorem? | [Time and two tests](../ThreeBody/SpatialRadialCentral.lean#L48) · [Guarantee, equality and domain](../ThreeBody/SpatialRadialInterval.lean#L74) |
| Why can the estimate only increase? | [Derivative](../ThreeBody/SpatialRadialDuration.lean#L55) · [Positive coefficient](../ThreeBody/SpatialRadialWeight.lean#L39) · [Across binary contacts](../ThreeBody/SpatialRadialClock.lean#L37) |
| Can we reach any earlier time? | [Size bound](../ThreeBody/SpatialRadialFloor.lean#L59) · [Both directions](../ThreeBody/SpatialRadialSafety.lean#L29) · [Position budget](../ThreeBody/SpatialRadialSafety.lean#L55) |
| What rules out equality? | [Strict extension](../ThreeBody/SpatialRadialGain.lean#L58) · [Velocity](../ThreeBody/SpatialRadialResidual.lean#L53) · [Acceleration](../ThreeBody/SpatialRadialRigidity.lean#L49) · [Starting test](../ThreeBody/SpatialRadialCentral.lean#L61) |
| Is the time sharp? | [Exact arc](../ThreeBody/SpatialRadialFit.lean#L81) · [Newton’s equations](../ThreeBody/SpatialRadialLaws.lean#L31) · [Equality in both directions](../ThreeBody/SpatialRadialEnd.lean#L66) · [Full time interval](../ThreeBody/SpatialRadialInterval.lean#L65) |

## 45. Following the bodies as they separate

[Six paths](Passage.md) · [All audited steps](AuditPassage.md) · [Reproduce them](../checks/README.md#following-the-bodies-after-contact)

| Question | Proof |
| --- | --- |
| What checks the proposed polynomial? | [Derivative bound](../ThreeBody/SpaceLocalCell.lean#L63) · [Test](../ThreeBody/SpaceLocalStep.lean#L55) · [Every point](../ThreeBody/SpaceLocalStep.lean#L69) |
| Does a sequence of steps retain the error bound? | [Step end](../ThreeBody/SpaceLocalStep.lean#L90) · [Sequence](../ThreeBody/SpaceLocalTrace.lean#L57) |
| What ties the answer to the physical time? | [Clock bracket](../ThreeBody/SpaceLocalClock.lean#L83) · [Search](../ThreeBody/SpaceLocalTrace.lean#L88) · [Physical error](../ThreeBody/SpaceLocalCartesian.lean#L66) |
| Are the bodies apart on opposite sides of a real collision? | [Separation](../ThreeBody/SpaceLocalClear.lean#L53) · [Crossing](../ThreeBody/SpaceLocalCrossing.lean#L62) |

## 46. Deciding collapse at the estimated time

[Explanation](RadialTime.md#testing-rational-inputs) · [All audited steps](AuditEndpoints.md) · [Run the test](../checks/README.md#testing-the-collapse-time)

| Question | Proof |
| --- | --- |
| Can the acceleration test handle irrational distances? | [Components](../ThreeBody/SpatialForceRadicals.lean#L31) · [Force test](../ThreeBody/SpatialCentralCheck.lean#L28) |
| Do the two tests give exactly the physical criterion? | [Equivalence](../ThreeBody/SpatialRadialCheck.lean#L41) · [Verdicts](../ThreeBody/SpatialRadialVerdict.lean#L42) · [Whole interval](../ThreeBody/SpatialRadialVerdict.lean#L55) |
| Can equal initial measurements give different outcomes? | [Common values](../ThreeBody/SpatialEndpointTwins.lean#L17) · [Different flights](../ThreeBody/SpatialEndpointTwins.lean#L39) |
| Can this succeed when the quadratic test stops? | [Exact comparison](../ThreeBody/SpatialEndpointLine.lean#L63) |
| Does a tiny displacement matter? | [Equilateral](../ThreeBody/SpatialEndpointTilt.lean#L24) · [Displaced](../ThreeBody/SpatialEndpointTilt.lean#L29) |

## 47. Position and velocity through time 12

[Explanation and graph](Twelve.md) · [All audited steps](AuditTwelve.md) · [Run the checker](../checks/README.md#following-the-orbit-to-time-12)

| Question | Proof |
| --- | --- |
| What bounds the error in the forces? | [Sensitivity](../ThreeBody/SpaceNewtonForces.lean#L45) · [Polynomial test](../ThreeBody/SpaceNewtonPairs.lean#L72) |
| Are the large integer products exact? | [Coefficient recovery](../ThreeBody/SpaceNewtonMultiply.lean#L63) |
| Are the errors controlled at every time? | [Within a step](../ThreeBody/SpaceNewtonTube.lean#L78) · [Step check](../ThreeBody/SpaceNewtonVerify.lean#L61) · [All steps](../ThreeBody/SpaceNewtonProblem.lean#L53) |
| What fixes the starting data, final time and tolerances? | [General theorem](../ThreeBody/SpaceNewtonTwelve.lean#L71) · [Original spatial example](../ThreeBody/SpaceNewtonTwelve.lean#L84) |

## 48. Seven distinct encounters and the accuracy of the predictions

[Counting the encounters](Encounters.md) · [All supporting declarations](AuditEncounters.md)

| Question | Lean proof |
| --- | --- |
| Can a pair make an extra approach during a step? | [Excluding a minimum](../ThreeBody/SpaceNewtonEventExclude.lean#L52), [isolating a unique minimum](../ThreeBody/SpaceNewtonEventReport.lean#L72) |
| How do we count every visit and rule out overlap? | [All minima](../ThreeBody/SpaceNewtonEventCensus.lean#L64), [separate visits](../ThreeBody/SpaceNewtonEventEpisodes.lean#L45), [count](../ThreeBody/SpaceNewtonEventEpisodes.lean#L64) |
| Which pair came closest over the full closed time interval? | [Fifth visit](../ThreeBody/SpaceNewtonEventClosest.lean#L73) |
| What does each successful test imply from the original initial data? | [Motion and seven visits](../ThreeBody/SpaceNewtonEventResult.lean#L64), [comparison with all fourteen predictions](../ThreeBody/SpatialNominalResult.lean#L49) |

## 49. Two complete calculations inside the kernel

[Inputs, numerical bounds and reproduction](KernelRuns.md) · [All supporting declarations](AuditKernelRuns.md)

| Question | Lean proof |
| --- | --- |
| Can the kernel evaluate the trajectory test on the original starting data? | [Step at time 0.1](../ThreeBody/SpatialInitialCheck.lean#L25), [rational answer](../ThreeBody/SpatialInitialResult.lean#L26), [full conclusion](../ThreeBody/SpatialInitialResult.lean#L39) |
| Can it handle multiple encounters? | [Seventeen steps](../ThreeBody/SpatialFlybyCheck.lean#L16), [two separate visits](../ThreeBody/SpatialFlybyResult.lean#L32), [physical conclusion from the launch data](../ThreeBody/SpatialFlybyTurns.lean#L48) |
| Does it reject altered reports and physical data? | [Fourteen negative tests](../ThreeBody/SpatialFlybyControls.lean#L25) |

## 50. Following the motion through times 24 and 49

[Starting state and results](LongRun.md) · [All supporting declarations](AuditLongRun.md) · [Reproduction](../checks/README.md#checking-the-longer-trajectories)

| What is checked? | Declaration |
| --- | --- |
| The full calculation through time 24 | [`Extended.run24`](../ThreeBody/SpatialLongConfirm.lean#L41) |
| All 27 visits through time 49, the closest one and counts by pair | [`Extended.run49`](../ThreeBody/SpatialLongConfirm.lean#L51) |
| The same result when reading the steps one at a time | [`Extended.stream49`](../ThreeBody/SpatialLongConfirm.lean#L67) |
| Recovery of the two shorter lists and the early predictions | [`Extended.history49`](../ThreeBody/SpatialLongHistory.lean#L45) |

## 51. Crossings and duration of the close visits

[The results](Crossings.md) · [All supporting declarations](AuditCrossings.md) · [Reproduction](../checks/README.md#checking-entry-and-exit-times)

| What is checked? | Declaration |
| --- | --- |
| Direction, uniqueness and order of entries and exits | [`Surface.Profile`](../ThreeBody/SpaceNewtonSurfaceProfile.lean#L42) |
| Total time equals the sum of the disjoint visit lengths | [`Extended.duration_eq`](../ThreeBody/SpatialVisitDuration.lean#L46) |
| Shares by pair and by observation time | [`Extended.durations`](../ThreeBody/SpatialTimingShare.lean#L34) |
| Fourteen crossings and seven minima through time 12 | [`Extended.schedule12`](../ThreeBody/SpatialTimingSeven.lean#L31) |
| All 81 events through time 49 | [`Extended.schedule49`](../ThreeBody/SpatialTimingResult.lean#L49) |

## 52. Perturbing positions, velocities, masses and gravity together

[Input ranges and conclusions](Families.md) · [All supporting declarations](AuditFamilies.md) · [Reproduction](../checks/README.md#changing-all-the-inputs)

| What is checked? | Declaration |
| --- | --- |
| One calculation handles every launch in the real input box | [`Family.uniform`](../ThreeBody/SpatialFamilyTest.lean#L59) |
| Reading one step at a time gives the same test | [`Family.replay`](../ThreeBody/SpatialFamilyCases.lean#L42) |
| Seven visits, including the closest, for the whole shorter family | [`Family.through12`](../ThreeBody/SpatialFamilySeven.lean#L57) |
| The complete history through time 49 for all allowed inputs | [`Family.through49`](../ThreeBody/SpatialFamilyHistory.lean#L64) |
| Entry, minimum and exit times and closest distances for two perturbed flights | [`Family.visits_diameter`](../ThreeBody/SpatialFamilyEvents.lean#L30) |
| The shortest and longest visits | [`Family.extremes`](../ThreeBody/SpatialFamilyExtrema.lean#L40) |

## 53. Accuracy of the encounter formulas as launch speeds change

[Input limits and error allowances](Predictions.md) · [All supporting declarations](AuditPredictions.md) · [Reproduction](../checks/README.md#checking-the-speed-formulas)

| What is checked? | Declaration |
| --- | --- |
| The coefficients bound the slope of every formula | [`Family.table_slopes`](../ThreeBody/SpatialResponseSlope.lean#L47) |
| How much the value of each polynomial can move | [`Family.center_move`](../ThreeBody/SpatialResponseVariation.lean#L27) |
| Comparison with the actual encounter times and distances | [`Family.predictions`](../ThreeBody/SpatialResponseQuarter.lean#L45) |
| How much each velocity component can vary independently | [`Family.Around`](../ThreeBody/SpatialResponseAround.lean#L30) |
| All fourteen errors, allowing simultaneous changes to other inputs | [`Family.calibrated`](../ThreeBody/SpatialResponseResult.lean#L43) |
| A common multiplier in a closed interval | [`Family.interval`](../ThreeBody/SpatialResponseResult.lean#L55) |

## 54. Tracking the direction of errors through close encounters

[What survives a change to the inputs?](Transport.md) · [All supporting declarations](AuditTransport.md) · [Reproduction](../checks/README.md#tracking-signed-errors)

| What is checked? | Declaration |
| --- | --- |
| The estimates apply to every real input in the box | [`Study.uniform`](../ThreeBody/SpatialTransportPhysical.lean#L25) |
| The streamed check agrees with the mathematical test | [`Study.streaming`](../ThreeBody/SpatialTransportStudy.lean#L53) |
| Each pass has the same identity and the fifth remains closest | [`rankWide`](../ThreeBody/SpatialTransportRankWide.lean#L30) |
| The ninth is closest among 27 visits | [`rankDistant`](../ThreeBody/SpatialTransportRankDistant.lean#L30) |
| How much each event can move between any two paths | [`event_spread`](../ThreeBody/SpatialTransportSpread.lean#L36) |
| All fourteen error estimates as the multiplier and other inputs vary | [`table_test`](../ThreeBody/SpatialTransportPredictions.lean#L31) |

## 55. Time of triple collapse at zero or positive energy

[Explanation and examples](PositiveTime.md) · [All supporting declarations](AuditPositiveTime.md) · [Numerical checks](../checks/README.md#checking-the-collapse-time-bounds)

| What is checked? | Declaration in `Sundman.RadialSeries` |
| --- | --- |
| Both bounds on the time of triple collapse | [`dates`](../ThreeBody/RadialSeriesDates.lean#L44) |
| The same bounds on the remaining time | [`window`](../ThreeBody/RadialSeriesWindow.lean#L20) |
| The lower endpoint uses only initial energy, size and inward rate | [`from_data`](../ThreeBody/RadialSeriesImprovement.lean#L23) |
| Error after any finite number of terms | [`initial_interval`](../ThreeBody/RadialSeriesInput.lean#L30), [`initial_width`](../ThreeBody/RadialSeriesInput.lean#L35) |
| Pure contraction characterizes the earliest time | [`fastest_iff`](../ThreeBody/RadialSeriesFastest.lean#L28) |
| An equilateral start characterizes the latest time | [`slowest_iff`](../ThreeBody/RadialSeriesExtremes.lean#L39), [`both_equal`](../ThreeBody/RadialSeriesExtremes.lean#L51) |
| Both simpler bounds are strict at positive energy | [`positive_bounds`](../ThreeBody/RadialSeriesImprovement.lean#L38) |
| At zero energy the first term suffices | [`zero_bounds`](../ThreeBody/RadialSeriesImprovement.lean#L48) |

## 56. One deadline to test the whole future

[What the test can decide](Future.md) · [All supporting declarations](AuditFuture.md) · [Reproduction](../checks/README.md#testing-the-whole-future)

| Question | Lean proof |
| --- | --- |
| When is reaching one time equivalent to a complete future? | [`one_time`](../ThreeBody/SpatialPositiveTest.lean#L30), [`fourth_test`](../ThreeBody/SpatialPositiveTest.lean#L63) |
| How do we compute that time with rational numbers? | [`observation_iff`](../ThreeBody/SpatialPositiveObservation.lean#L47) |
| Is there a finite successful search limit precisely for complete futures at nonnegative energy? | [`completeFuture_iff`](../ThreeBody/SpatialPositiveDecision.lean#L31) |
| When does the inward speed alone settle the question? | [`lacksSpeed_all`](../ThreeBody/SpatialPositiveEscape.lean#L39) |
| How do rational estimates guarantee a query time? | [`early_safe`](../ThreeBody/SpatialPositiveEarly.lean#L24), [`early_iff`](../ThreeBody/SpatialPositiveComplete.lean#L42) |
| Does the extended program return valid positions and preserve the existing answers? | [`secure_ok`](../ThreeBody/SpatialPositiveAnswer.lean#L40), [`secure_extends`](../ThreeBody/SpatialPositiveAnswer.lean#L53) |
| Can Lean check examples with zero angular momentum? | [`reachable`](../ThreeBody/SpatialPositiveExamples.lean#L51), [`entire`](../ThreeBody/SpatialPositiveExamples.lean#L65) |

## Complete axiom audit

These 21993 declarations are grouped by their role in the proofs. The [verification guide](Verification.md) also lists the source modules.

* [Direct collapse, first alignment and the Euler action](AuditClassical.md)
* [Close encounters, measurements and repeated crossings](AuditEvidence.md)
* [Velocities, launch counts and collapse energies](AuditLaunches.md)
* [Shape change and speed bounds](AuditShape.md)
* [Turning, side order and the middle body](AuditSides.md)
* [Recovering a release, contact time and stability](AuditHistory.md)
* [Time bounds and moving starts](AuditMotion.md)
* [Possible lineups, binary collisions and excluded records](AuditLineups.md)
* [Reconstructing a fall from one observation](AuditSnapshot.md)
* [Flat starts and the three boundary curves](AuditBoundary.md)
* [The shape, size and time limits near a close pair](AuditPower.md)
* [A falling triangle with one distant body](AuditAngles.md)
* [Almost isosceles motion for all time](AuditEscape.md)
* [Spatial motion through two-body collisions](AuditSpace.md)
* [One series and a finite position certificate](AuditSeries.md)
* [An executable search for the requested time](AuditSearch.md)
* [Following a flight with many short series](AuditSteps.md)
* [A bound on the auxiliary clock from initial positions and velocities](AuditHorizon.md)
* [A position search with a budget fixed by the starting data](AuditPlan.md)
* [Computing the polynomial field and series coefficients in Lean](AuditArithmetic.md)
* [Certified coefficients and position search from transformed inputs](AuditDyadic.md)
* [A position program from masses, positions, velocities and a time](AuditCartesian.md)
* [The position program on the seven-pass input and supporting lemmas](AuditCoverage.md)
* [Reusing one calculation for many time queries](AuditReuse.md)
* [Computing many positions with common coefficients](AuditWindow.md)
* [Guaranteeing a time interval at zero angular momentum](AuditSafety.md)
* [Reconstructing a collision from ordinary Cartesian starting data](AuditImpact.md)
* [Finding the impact positions with a bounded search](AuditRecovery.md)
* [One series table on both sides of a collision](AuditCrossing.md)
* [The earliest possible triple collision at negative energy](AuditRadialTime.md)
* [Taking longer steps through contact from ordinary inputs](AuditPassage.md)
* [An exact decision at the negative-energy deadline](AuditEndpoints.md)
* [A Newtonian position and velocity check through physical time 12](AuditTwelve.md)
* [Seven minima, seven separate visits and fourteen predictions](AuditEncounters.md)
* [Two examples checked entirely by the Lean kernel](AuditKernelRuns.md)
* [Twenty-seven encounters through time 49](AuditLongRun.md)
* [How long the bodies spend close together](AuditCrossings.md)
* [Stability under independent changes to all 22 inputs](AuditFamilies.md)
* [Checking the fourteen prediction formulas at changing launch speeds](AuditPredictions.md)
* [Signed error bounds for the seven and twenty-seven close passes](AuditTransport.md)
* [Sharp time bounds for total collision at nonnegative energy](AuditPositiveTime.md)
* [One observation for the entire future and a stronger forecast test](AuditFuture.md)
* [Seven encounters across a continuous range of launch velocities](AuditRibbon.md)
* [Position forecasts at the earliest possible triple collision](AuditEndpoint.md)
* [Exact identification from two readings and the sharp error limit](AuditSecants.md)
* [Permanent escape for Burrau’s Pythagorean triangle](AuditBurrau.md)
* [Escape from a neighborhood of Burrau’s triangle](AuditRobustEscape.md)
* [Improving a launch estimate after missing and corrupted measurements](AuditRefine.md)
* [The limiting ellipse and every direction around it](AuditEllipse.md)
* [An earlier escape test for Burrau’s triangle](AuditEarly.md)
* [A closed kernel proof for the Pythagorean triangle](AuditRadix.md)
* [Permanent escape and collision avoidance](AuditDeparture.md)
* [Recognizing permanent escape at a single observation](AuditRecognition.md)
* [When the two right triangles pass the six comparisons](AuditObservation.md)
* [Searching for escape from the starting data](AuditDetector.md)
* [Two kinds of permanent escape and the limiting orbit](AuditAsymptote.md)
* [An escaping body and infinitely many binary collisions](AuditRecurrent.md)
* [Recognizing escape with a bounded pair at any energy](AuditWork.md)
* [Periodic limits, near misses and computability](AuditAxis.md)
* [Collision-free escape with a sharp distance formula](AuditTorque.md)
* [Near misses at prescribed energy and angular momentum](AuditIntegrals.md)
* [Instantaneous speeds during escape](AuditSpeeds.md)
* [Choosing a unique launch for repeated near misses](AuditTuning.md)
* [When a distance decreases during permanent escape](AuditReversals.md)
* [Which launches produce a collision](AuditContacts.md)
* [A higher-precision calculation of the sideways velocity](AuditWave.md)
* [How the closest approach changes with the launch velocity](AuditSensitivity.md)
* [Choosing a closest approach and proving a safe interval](AuditAiming.md)
* [The spacing of collision velocities and the two sides of the limiting launch](AuditSpacing.md)
* [From launch velocity to final rotation and back](AuditSpin.md)
* [How often a very close approach occurs](AuditChance.md)
* [Which pass is closest and when the answer changes](AuditClosest.md)
* [The time and pass count for a rare close approach](AuditWaiting.md)
* [The order-five calculation, the closest pass and a finite probability bound](AuditBoxes.md)
* [Bias in the launch distribution](AuditSampling.md)
* [First and last visits below a fraction of the late gap](AuditWindows.md)
* [Exactly 22 collision velocities and the closest pass](AuditPrecision.md)
* [Which escaping systems keep colliding?](AuditRecurrence.md)
* [What can the size of the system tell us?](AuditFinalMotion.md)
* [Which velocities collide at fixed energy and momenta?](AuditVelocitySphere.md)
* [What can partial readings of the system’s size reveal?](AuditSizeSamples.md)
* [How much does the size at launch determine?](AuditFiniteRecord.md)
* [Can we recover the orbit of the pair and all three masses?](AuditSlowPair.md)
* [How many derivatives determine all three distances?](AuditSideRecord.md)
* [Can six measurements at release identify three masses?](AuditSixReadings.md)
* [What do collisions reveal about the masses?](AuditImpactRecord.md)
* [How much of the actual motion do three distances determine?](AuditSameMotion.md)
* [When does one size graph determine the whole orbit?](AuditLateWeights.md)
* [Reconstructing the motion from one size graph](AuditOneGraph.md)
* [Testing two starts and distinguishing a list with one observation](AuditOrbitTest.md)
* [One collision of unequal partners](AuditAxialContact.md)
* [The exact limit of the eight-reading test](AuditAxialThreshold.md)
* [One collision at any angle with known masses and energy](AuditAnyContact.md)
* [Exactly how much of one collision is enough?](AuditSharpOrders.md)
* [Counting the possible orbits from one collision](AuditTwoOrbits.md)
* [When one more derivative separates two orbits](AuditAngleTest.md)
* [Which collision records are physically possible?](AuditCollisionData.md)
* [How many derivatives are necessary?](AuditSharpAngles.md)
* [One finite comparison at any time](AuditAllOrders.md)
* [Two different mass triples agree through order 23](AuditLongMatch.md)
* [The sign of the energy can stay hidden through order 25](AuditHiddenEnergy.md)
* [How many size readings are enough to decide between known motions?](AuditThreeChoices.md)
* [The first order that guarantees finitely many orbits](AuditFiniteOrbits.md)
* [Five alternatives with the masses unknown and two with the same masses](AuditMoreOrbits.md)
* [The sharp universal order with known masses and gravity](AuditTwenty.md)
* [A test for infinitely many motions at order 15](AuditFreeDirection.md)
* [Nine size coefficients are necessary and sufficient for a finite list](AuditNineNumbers.md)
* [When the entire motion is symmetric in time](AuditReversal.md)
* [The exact cutoff for a mass list and a calculator for two rational ratios](AuditMassTest.md)
* [The minimum number of coefficients with known masses](AuditSixNumbers.md)
* [Three exact coefficients are necessary and sufficient to detect time symmetry](AuditThreeNumbers.md)
* [Triple collapse, near misses and how the velocities are supplied](AuditNearCollapse.md)
* [Which masses require the longest records?](AuditThreeRatios.md)
* [The exact transition and the minimum cost in polynomial signs](AuditTwoSigns.md)
* [How accurately must the mass ratio be measured?](AuditMassPrecision.md)
* [The number of exceptional masses for any pair and the accuracy needed to predict it](AuditLightSplit.md)
* [Which rounded readings identify the required order?](AuditRounding.md)
* [Which collision order suffices for any three positive masses](AuditThresholds.md)
* [The sharp universal cutoff and the interval of splits that first need order 18](AuditCriticalMass.md)
* [Exact counts for all 500,000 splits of one million mass units](AuditMillionSplits.md)
* [How to classify 500,000 splits in at most 34 tests](AuditGridSearch.md)
* [Why the first mass threshold has no formula in radicals](AuditCriticalAlgebra.md)
* [What twelve readings can recover](AuditReadingTable.md)
