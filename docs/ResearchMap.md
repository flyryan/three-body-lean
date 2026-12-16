# How close are we to a general solution?

[Project](../README.md) · [Timeline](Timeline.md) · [Formal checks](Verification.md) · [Literature](References.md)

Suppose you know the masses, positions and velocities of three stars. You can ask where they will be in twelve years. You can also ask whether all three will *ever* fall into the same point. A calculation that answers the first question can leave the second wide open.

**We have a proof of how far the motion continues.** For any three distinct positions and any velocities in space, [one longest flight](Spatial.md) obeys the stated rules for two-body collisions. It runs until all three meet, or forever. A [convergent series](Series.md) gives the positions to any positive tolerance throughout this interval. A finite endpoint requires zero angular momentum. Deciding which starts reach that endpoint and forecasting an unfamiliar system within a practical budget remain separate problems.

Throughout, each body is a point and gravity follows Newton’s law. Real stars have size and internal structure. The equations in this model give no rule for what comes out of a total collision.

## What the latest calculations tell us

* In [Burrau’s triangle](Burrau.md), Lean’s kernel checks all [3,896 steps through time 72](Kernel.md) and proves which body escapes forever. It also excludes every future collision. A second calculation uses only [integer arithmetic](../checks/burrau/README.md).
* For the [36–77–85 triangle](RightTriangle.md), Lean checks all 410 steps from rest and two proofs of permanent escape after time 67. [Both escape tests](Escape.md) apply to arbitrary positive masses. Failure at one instant leaves the outcome open.
* With [six fixed comparisons](Detection.md) a single observation can prove permanent escape. If the third body escapes at least linearly and the other two stay between two fixed positive distances, [every sufficiently late observation succeeds](../ThreeBody/SpaceFlyoutRecognition.lean#L26).
* The [escape program](Detector.md) finds a successful observation from the starting data whenever that outcome occurs. A [general estimate](PairEnergy.md) bounds the errors in the limiting relative velocity and in the pair’s energy. [One periodic two-body solution](Kepler.md) tracks the pair’s relative position and velocity with errors bounded by a constant times the inverse square of time.
* At negative energy, [four comparisons](Ejection.md) can establish that one body escapes regardless of collisions within the pair. A [verified example](../ThreeBody/SpaceFlyoutHitReports.lean#L65) has a collision in every open interval of four time units after launch.
* At any energy, the [bounded-pair test](Bounded.md) recognizes escape even with repeated collisions. At negative energy [two diameter readings](Bounded.md#two-measurements-without-naming-the-escaping-body) can establish that someone escapes without identifying the body.
* [The limiting motion](Radial.md) of that pair is unique. The straight-line case has one minimum and one maximum of the actual separation in every sufficiently late cycle.
* [Which escaping systems keep colliding?](Recurrence.md) A single observation of the geometry decides whether the bounded pair collides infinitely many times. [The proof](LongRange.md) shows how the escaping body can keep the pair apart even when their closest distances tend to zero.
* [When can a pair keep returning?](LateReturns.md) At zero or positive energy, repeated returns below a fixed distance force the third body to escape.
* [How does the system end up?](FinalMotion.md) The long-term behavior of the moment of inertia distinguishes all seven types of final motion and identifies the mass of a body separating from a pair. [One integer per unit of time](SizeSamples.md) still suffices when the entire list is available.
* [Do two launches have the same size graph?](AllOrders.md) A uniform finite list of exact derivatives suffices at any shared time, even during a binary collision.
* [How many derivatives determine all three distances?](SideRecord.md) At fixed masses and gravity, five is the sharp upper bound. An exact test takes positions and velocities as input.
* [When are the actual motions equivalent?](SameMotion.md) One change of reference frame suffices unless a permanently equilateral triangle turns in opposite directions. In a plane the sharp upper bound on the derivative order is three.
* [Can we weigh the bodies at the instant of release?](SixReadings.md) At rest, six readings suffice for a triangle of positive area with at least two unequal sides. Known gravity fixes the mass scale.
* [Can one collision identify the motion in three dimensions?](Twenty.md) With masses and gravity known, the smallest order that works for every mass triple is 20. [Supply the energy too](AnyContact.md) and it drops to 16.
* [How much detail is necessary?](SharpOrders.md) The worst case with masses and energy fixed requires order 16. For aligned collisions passing a slope and energy test, even with unknown masses we can give a sharp answer.
* [Can different mass triples give the same readings?](TwoOrbits.md) Even at order 16 and with energy and angular momentum known, exactly two orbits can fit.
* [Does the next measurement separate the two?](AngleTest.md) Six coefficients tell us whether to expect a difference at order 17, given the two conserved quantities.
* [Which orders are sharp?](SharpAngles.md) With changing squared cosine the answer can be 15 or 17. With known masses and equal colliding partners, the energy requires 12 or 14 and the orbit requires 16.
* [Which collision records can gravity produce?](AllOrders.md#could-any-collision-produce-these-numbers) Eleven numbers give a test at any order. [Two unequal mass triples](CollisionData.md) agree through 19 and first differ at 20.
* [How long can a tie last?](LongMatch.md) Two orbits with the same energy and angular momentum match through 23 and separate at 24. The proof includes the [precision needed to tell the two apart](LongMatch.md#what-if-the-instrument-has-a-small-error).
* [Can the graph tell us the sign of the energy?](HiddenEnergy.md) Even opposite signs can give identical coefficients through 25. The first difference also sets the scale of the measurement error we can tolerate.
* [When does one collision leave only finitely many orbits?](FiniteOrbits.md) Order 15 can leave a continuum. Order 16 always leaves at most 120. One extra size reading can determine the whole graph.
* [Which records hide a direction?](FreeDirection.md) At order 15, two tests decide whether the next coefficient can vary continuously.
* [How many coefficients do we need for a finite list?](NineNumbers.md) Nine without the masses. With known masses and a known collision, [six are enough](SixNumbers.md) and five can fail.
* [Does the entire orbit look the same in reverse?](Reversal.md) Three coefficients of the size graph answer this at any binary collision. With unknown masses, [three is the minimum](ThreeNumbers.md).
* [Which order does a particular mass list need?](MassTest.md) Try the calculator with three masses or two ratios. The proof covers every positive value of gravity.
* [How often is order 18 insufficient?](ThreeRatios.md) With two lighter masses fixed, at most three choices of the heaviest mass. With 41 and 59 all three occur.
* [How simple can the decision be for masses 41, 59 and a rational heaviest mass?](TwoSigns.md) Two rational polynomial signs suffice. One fails, and at least one polynomial must have degree 29 or more.
* [How accurate a measurement will choose the right order?](MassPrecision.md) For each bound on the denominator of that rational ratio, two neighboring fractions give the sharp limit. The calculator also tests individual readings.
* [Which order works for any three masses?](Thresholds.md) A continuous threshold and two finite lists give the exact answer. With real masses, [a finite string of digits may never settle the question](Thresholds.md#arbitrary-real-masses).
* [Where does order 16 first fail?](CriticalMass.md) At the exact heavy ratio, a single split requires 18. Just beyond it the splits form one interval. The proof bounds the motion of its endpoints.
* [Can the threshold be written using roots?](CriticalAlgebra.md) Neither the heavy ratio nor the lighter share can. The proof identifies the exact numbers and shows that the first has degree 401 and the second 802.
* [How fast can the count change?](MillionSplits.md) For a million units, four certificates per heavy mass determine all 500,000 possible splits.
* [How do we find the boundaries?](GridSearch.md) For the same total, at most 34 tests suffice throughout the range near the first transition.
* [How many heaviest masses need orders 19 or 20 for any pair of lighter masses?](LightSplit.md) The smaller share of the lighter pair gives the exact count. It passes from three to two, then one at a single share, then zero.
* [Can a more precise rounded measurement lose the answer?](Rounding.md) Yes. For the 41-to-59 family the first two working precisions determine all the others. There is a sharp bound on the length of a gap over changes of unit.
* [How many motions can fit the same numbers?](MoreOrbits.md) Five through order 17 and three through 19. If masses and gravity are known, at most two through 16 and sometimes still two through 19.
* [How many readings are enough?](ThreeChoices.md) For any finite list of predictions, two dates suffice if the error bound is known. Three dates cover all accuracies. Both counts are sharp.
* [What does the size graph tell us near a collision?](ImpactRecord.md) In a two-contact example it gives the three masses, the participating pairs, the energy and the angular momentum magnitude.
* [When does one size graph determine the whole orbit?](OneGraph.md) For a recurrent colliding pair during escape, arbitrary positive masses are allowed. [Seven local quantities](LateWeights.md) already recover the masses at known gravity from arbitrarily late matches.
* [Why measure an eighth quantity at a collision?](AxialContact.md) Two different motions with the same unequal masses, energy and first collision time can agree on the first seven.
* [When do all eight readings fail?](AxialThreshold.md) Under the axial contact conditions, the guarantee for every split ends when the pair weighs about 6.71934806 times as much as the outside body.
* [Can we tell a list of proposed motions apart?](OrbitTest.md) One reading with some room for clock and size error can distinguish different size histories on any finite list. There is also an executable test for two rational launches.
* [Which three masses fit the record?](Weigh.md) In both right triangles, total mass and gravity are enough extra information to recover the escaping mass and the two other masses up to interchange.
* [A different family](NearMisses.md) has infinitely many shrinking near misses with no collision at any time. The [escape direction and the limiting line](Torque.md) determine the leading distance at closest approach.
* [Which sideways velocity works?](Tuning.md) For one equal-mass geometry Lean proves uniqueness and gives a way to calculate the answer. [Fourteen examples](Tuning.md#run-the-examples) need no trajectory calculation.
* [How many digits can we get from the starting data?](Wave.md) The calculation bounds all the future swings of the pair. Lean checks the algorithm. The [saved intervals](../checks/shooting/README.md) depend on the program runs.
* [What happens at nearby velocities?](Collisions.md) Each pass has one collision velocity. These velocities converge to the unique launch with shrinking near misses. The distance to the nearest such velocity, including the limit, bounds [how close the bodies can ever get](Collisions.md#how-close-can-they-ever-get).
* [How small is the gap if the velocity is slightly off?](Sensitivity.md) Near the limiting velocity, three distance estimates have the same leading multiplier. It comes from the rate at which the final angular momentum changes with the starting velocity.
* [Can we choose the gap?](Aiming.md) For a small positive limiting gap, one of the two launches always avoids collision. The second can collide once. An exact example covers two independent intervals of starting speeds.
* [How much room is there between two collision velocities?](Spacing.md) Compare the errors on the two sides of the limiting velocity, including what happens when all the starting velocities of the pair must be rational.
* [How likely is a very close pass?](Chance.md) Pick the velocity uniformly. As the target distance approaches zero, shrinking it by a factor of eight halves the chance of a visit in the limit.
* [Which pass comes closest?](Closest.md) Choose a velocity between consecutive collision settings. The best clearance occurs where the two corresponding passes tie. In another part of the launch interval, there is no closest instant.
* [How long until the first close pass?](Waiting.md) Among launches that ever reach a small target, one curve predicts the fraction seen by a deadline, measured in time or in passes.
* [Can a calculation at launch locate the closest pass?](Precision.md) Yes. One launch has a unique closest pass, the 19,640th. There are 22 nearby collision settings and 21 where two passes tie.
* [What if some velocities are more likely?](Sampling.md) The exact criterion identifies when the probability and waiting-time predictions keep working. An explicit counterexample changes both while preserving zero probability of collision.
* [When do close passes begin and end?](Windows.md) For a specified launch near the critical velocity we can predict the first and last times the pair comes within a fraction of its eventual closest-pass distance.
* [How much can a velocity error change collision risk?](Risk.md) At fixed outward speed a one-to-one adjustment preserves zero probability. A device that sends a range of inputs to one value can attain a sharp upper bound.
* [What rotation survives the escape?](Spin.md) One calculation at launch predicts the final angular momentum, bounds the starting velocity for a chosen result and tells us how much we may round it.
* In [three dimensions](Integrals.md) this can happen at any energy, for any masses and any positive angular momentum magnitude. In a plane zero angular momentum works too. [Starting the pair closer](GapScale.md) allows arbitrarily small leading constants at fixed energy and angular momentum.
* [Instantaneous relative speeds](Speeds.md) can keep changing even when the separation divided by time has a limit. The two right triangles give [explicit intervals of speeds](../Orbits.lean#L47). Both outer speeds converge only for [a circle perpendicular to the escape direction](../ThreeBody/SpatialPassageClassification.lean#L30).
* [Even a distance can keep reversing direction](Reversals.md) on a permanent escape. For each of the two right triangles, a fixed companion sees repeated approach followed by recession.
* [One family of launches](Axis.md) separates repeated collisions from arbitrarily close misses. An [exact decision from a velocity program](Names.md) is impossible even for the first four time units. An explicitly supplied fraction settles this family immediately.
* [A sphere of possible velocities](VelocitySphere.md) gives exactly two colliding launches at fixed positions, energy, momenta and initial expansion rate. All others have a positive minimum separation bound. Even for this family, [contact in a fixed time window is undecidable](FixedData.md) if a program supplies successively better estimates of the rational velocities.
* [Can the three bodies nearly collapse without ever meeting?](NearCollapse.md) One launch has every gap between four and five millionths at a known time. A separate family gives a limit on deciding triple collapse from a velocity program.
* A [sharper test](Work.md) works on a launch where the escaping body starts in the closest pair. The [best distance cutoff](Work.md#choosing-the-length) covers both energy equalities.
* The two heavier bodies [approach a fixed ellipse](Ellipse.md). A bound on the time needed to visit every direction lets us prove that every point on the ellipse is approached arbitrarily closely.
* [Moving the endpoint time slightly](Early.md) allows larger initial errors. The numerical test with independent changes in 18 components reaches an escape condition near time 60.59.

* The kernel checked [two numerical examples](KernelRuns.md) from start to finish. One gives rational positions and velocities at time 0.1. In the other, it counts exactly two close approaches and identifies the pairs.
* In the [seven-pass test](Encounters.md), the Lean program found seven separate visits below 0.6. It checked all three pairs at all times through time 12, including the gaps between samples. The [final position error](Twelve.md) is below $`6\times10^{-24}`$ per body.
* The [Lean program](Cartesian.md) can start with positions and velocities in the original frame. A separate Newtonian check confirms all 36 position vectors in twelve short tests.

* The [collapse count](CollisionCounts.md) would classify all nonnegative energies for one triangle, including paths with earlier lineups. Extending the count to arbitrary triangles involves exact tests for equality.
* The [zero-angular-momentum argument](PeriodicMotion.md) asks which orbits exist. It does not select a future for a measured starting state.
* The [solver](Motion.md) can return positions and distances with error bounds. The [uncertainty results](Uncertainty.md) ask how those answers change if many possible starting states fit the measurements.

## What already existed

Away from collisions, Newton's differential equations determine a unique local motion. A collision of just two bodies can be handled by a change of coordinates and a different clock. In 1912, [Karl Sundman](https://projecteuclid.org/journals/acta-mathematica/volume-36/issue-none/M%C3%A9moire-sur-le-probl%C3%A8me-des-trois-corps/10.1007/BF02422379.pdf) gave a convergent series solution for the case of nonzero total angular momentum. That condition rules out total collapse. [Heggie](https://link.springer.com/article/10.1007/BF01227621) gave a common system of equations regular at collisions of any pair. [Moeckel and Montgomery](https://arxiv.org/abs/1202.0972) explain how to treat all three binary collision singularities in the plane. [Majorant series for the N-body problem](https://arxiv.org/abs/2103.12839) discusses explicit convergence bounds and time changes.

These results leave plenty to do. A convergent series can take an impractical number of terms. An accurate simulation can miss an event between two samples. Predicting positions before a collision is a different task from deciding whether the collision will occur.

## How to read the evidence

* **Lean** checks the precise statements in the [proof index](ProofIndex.md). Some results assume numerical bounds. Applying them to a real trajectory requires a separate check of those bounds.
* **Written arguments** are [research drafts](drafts/README.md) for independent review. Their mathematical claims can extend beyond what Lean has checked.
* **Computations** test concrete examples or parts of a proof. The [calculation guide](../checks/README.md) lists the checks you can run here. The [prediction solver](Motion.md) and [four example checks](../checks/README.md#predicting-positions) are included here. Some earlier experiments are available only as reports.

## 1. Which paths are forced by an endpoint?

**Lean.** In the action problem, a fast path pays a high kinetic cost. A path that brings bodies close pays a high potential cost. To compare two paths, add these costs over the trip. For certain straight-line expansions out of collision the lowest possible cost is attained on the line. With equal outer masses the dividing value is a middle mass of $`55/4`$ times either one. The [Euler proof](Euler.md) handles arbitrary positive masses, includes equality, and allows the competitors to move in space and vary their travel time. The threshold itself has a [published precedent](References.md).

**Lean.** Start with equal masses and zero energy at triple collision. Follow a triangle that changes shape. It must reach a first alignment. [Every possible lineup is reached](Existence.md), even when two bodies coincide at contact. Each fixes the earlier shape history. In fact every intermediate shape other than the equilateral starting shape determines both a unique history and a unique time fraction. The [first-alignment proof](FirstAlignment.md) explains what is fixed and which symmetries are ignored. A [continuous, reversible map of the disk](FirstAlignment.md#how-the-paths-fit-together) describes how the entire family changes if we move the target lineup.

**Written argument for unequal masses.** For three equal masses, every point on the rim can be the first lineup. The corresponding draft for unequal masses predicts two possibilities. Either the whole rim remains accessible or a continuous stretch of it becomes inaccessible to a changing triangle. In that second case, one exceptional path would approach a straight line forever without reaching it in finite time. This extension still needs a separate proof check. The [question of dropping a triangle from rest](References.md#a-distinct-initial-condition) has different starting conditions.

**Lean, for bodies released from rest.** [Equal masses are necessary and sufficient](SideOrdering.md) for every scalene release to reach a regular first lineup without changing its side order. They are also necessary and sufficient for [the longest side to always predict the middle body](FirstMiddle.md) on releases that reach such a lineup. The [crossing example](../ThreeBody/BoxCrossing.lean#L44) has a rational time bracket.

**Lean, reconstructing a fall.** At a known energy, the first lineup of a triangle released from rest [determines the entire fall](BrakeMap.md). The three distances retain their actual size and labels. The same result holds at a two-body collision. [Every colliding pair and every positive distance to the third body](BinaryLineups.md) determine exactly one starting triangle. All sufficiently close lineups are also possible and have nearby starting triangles. For three distinct points Lean proves that [some energy-compatible records are impossible](MissingLineups.md). The [boundary of the attainable set](LineupBoundary.md) consists of three curves. Every point on them is a limit from a unique flat start, with elapsed time converging to a positive value. For any choice of middle body and gap ratio, the [single intersection with the boundary](OneCutoff.md) gives an exact upper limit on the span. Every smaller positive span occurs and the limit itself is excluded. The [draft](drafts/brake_map.md) goes further on differentiability.

**Lean, one distant body.** For [releases from a triangle](Angles.md), the first lineup usually leaves a gap of sixth order in the initial separation ratio. Near a right angle the gap can shrink much faster. The [same estimate works for all angles](../ThreeBody/TiltAll.lean#L67). It predicts [a factor of 49](../ThreeBody/TiltComparison.lean#L76) between two specific experiments. At fixed starting distances there is [exactly one collision angle](Angles.md#the-unique-collision-angle) once the third body is far enough away. For unequal pair masses the first approximation to that angle leaves a [twelfth-order gap](Angles.md#how-precisely-can-we-aim).

**Lean, a pair close to collision.** On the boundary from increasingly flat triangles, [the final spacing fraction shrinks like the seventh power of the initial fraction](ClosePair.md). The next two relative corrections have the same coefficients for every mass triple. The same proof gives the rate at which the size and time thresholds change near a binary collision.

**Lean, a single picture before the lineup.** Suppose the bodies started from rest at an unknown triangle. Every noncollinear observation at a known positive time has [exactly one history](Snapshots.md), including all three velocities. Specifying the energy also works throughout its possible interval. A longer fall to the same target has higher energy. For a collision, [the time can again be any positive number](../ThreeBody/DatedCollision.lean#L47), with the history unique up to rigid placement. For three distinct bodies on a line, [every time above a positive limit works](ArrivalTimes.md). All three cases give a continuous, strictly increasing correspondence between the allowed times and energies.

**Lean, approaching a lineup from a moving start.** At zero angular momentum, [every finite first lineup has a warning](MovingLineup.md) at a time when all three bodies are still distinct. A highly stretched triangle can line up while all three distances increase. Waiting for the warning can take forever when the energy is nonnegative.

**Lean, how long until a lineup?** At negative energy and zero total angular momentum, [the three masses and the energy give an upper bound](LineupTime.md). The comparison with an earlier bound is strict for every unequal mass triple. The proof allows arbitrary starting velocities within these conditions. For a release from rest, [the first lineup time and positions vary continuously](BrakeMap.md#small-changes-in-the-release) even at collisions.

**Could we choose every later lineup too?** Imagine writing down the middle body at each crossing. The record 1 2 3 would rule out even a brief extra pair of 2s. A [separate draft](LineupSequences.md) proposes that any exact record can occur for equal or nearly equal masses. It uses negative energy and small nonzero angular momentum. A [further proposal](LineupSequences.md#could-we-keep-the-starting-triangle-fixed) allows any starting triangle in a specified energy range. Two specific systems also have a computer-assisted argument. The Lean result above concerns one first lineup after triple collision at zero energy.

**Lean, can near symmetry force exact symmetry?** No. For three equal masses at any prescribed negative energy with zero angular momentum, [one body can fly past the other two](AlmostSymmetric.md) while the shape stays arbitrarily close to one isosceles circle for all time. All three sides differ at the start. A [whole neighborhood of starts](../ThreeBody/EscapeFamily.lean#L37) on the same energy and angular momentum surface works, with one positive minimum separation for all three pairs. A [separate example](AlmostSymmetric.md#an-example-with-exact-starting-data) uses exact fractional initial data. Bounded motion remains open here.

## 2. Can we work backward from triple collapse?

Imagine running a film of three bodies flying apart backward. They start as a triangle and meet at one point. If they never line up before they meet, that is a **direct collapse**. The triangle can expand first and then shrink. If two of the bodies meet earlier, the collapse falls outside this definition.

**Lean.** Fix the three masses, the starting triangle and the motion of the center of mass. [Exactly one set of velocities](DirectCollapse.md) produces a direct collapse for each positive duration. Those velocities depend continuously on the starting triangle and the duration. There is also exactly one launch and collision time if we specify either nonnegative energy or nonnegative inward dilation. Dilation measures how fast the system’s mass-weighted squared size is shrinking. Specifying both energy and dilation allows at most one launch at **any** signs, including when the triangle initially grows.

**Lean.** Every starting triangle has a [lowest energy for direct collapse](DirectCollapse.md#why-there-is-a-lowest-energy). Each energy strictly between that minimum and zero admits [at least two distinct direct launches](../ThreeBody/DirectRange.lean#L50). They take different amounts of time. A [test using size, masses, gravity and energy](TwoLaunches.md) gives a range where exactly two work.

**Lean.** With rational starting data, the [launch program](ExactLaunch.md) checks for full exclusion, direct exclusion or direct collapse. When its tests are inconclusive it says so. The companion count applies to all real velocities at a given energy. On a [3–4–5 triangle](../ThreeBody/TurnExamples.lean#L57), Lean proves that at least two choices work but leaves the proposed one undecided.

**Lean and a separate calculation.** The distinction matters at negative energy. In an example with masses 17, 26 and 41 and $`G=1/378`$, place the bodies at $`(0,0)`$, $`(1,0)`$ and $`(3/5,7/10)`$. At centered energy $`-35/8`$ Lean [proves there are exactly two direct launches](../ThreeBody/UnequalLaunch.lean#L62). One shrinks immediately and arrives before $`1.11`$. The other expands first and arrives after $`6.145`$. The [calculation](../checks/README.md#negative-energy) puts their times near $`1.106`$ and $`6.152`$. Other velocities can lead to permanent escape. These times apply to the exact velocities specified in the calculation. Rounding those velocities can change the outcome.

**What if both launches start by shrinking?** For masses 8, 9 and 10, the [calculation at energy −9.579469011004](NegativeEnergy.md#one-triangle-two-arrival-times) gives two distinct arrival times even with that extra condition. A [proposed count](NegativeEnergy.md#when-two-answers-merge-into-one) explains when the two times would merge and when all direct launches would disappear.

**Lean, for direct motion.** The [equilateral case](RadialLaunches.md) has an exact test on the velocities and a complete count at every energy. A radial launch from any other triangle cannot lead to direct collapse.

**Lean, for the direction of motion.** The [side of middle length](Turning.md) must start turning away from the third body when viewed from the farther endpoint. In one example a [single pair](../ThreeBody/UnequalTurn.lean#L34) rules out direct collapse regardless of the velocity of the remaining body.

**Lean, for changing shapes.** In a direct fall the three sides become equal in proportion. A [bound on the rate of change](ShapeRate.md) can rule out proposed velocities even if the triangle is changing in the right direction.

**Lean, with earlier lineups allowed.** Nonzero angular momentum rules out triple collision. At nonnegative energy the system must also [shrink fast enough](StartingData.md#tests-on-the-initial-state). For an equilateral start there is a complete test. In a [worked example](StartingData.md#a-collision-at-exactly-one-sixth-of-a-time-unit) the bodies meet at exactly one sixth of a time unit. Arbitrarily small changes can preserve zero angular momentum and initial shrinkage while preventing triple collision.

**When could all three meet?** At nonnegative energy, [two time estimates](PositiveTime.md) bracket any triple collision. Lean checks both equality cases. The bounds still apply when two bodies have met earlier and the motion obeys the [continuation assumptions](../ThreeBody/TotalApproach.lean#L30). The [same two tests on the initial state](Endpoint.md) decide whether all three bodies meet at the lower time bound for every sign of the energy.

**Can we rule out a future collapse?** In three dimensions reaching [one calculated deadline](Future.md) implies a complete future at zero or positive energy. A search with increasing limits will find a proof whenever that is true for rational inputs. A motion that ends at triple collision will leave that search inconclusive at every limit.

**Calculation and partial Lean proof.** A [scalene example](StartingData.md#why-the-printed-digits-matter) at positive energy has three reported launches. One reaches collision directly and the others pass through a lineup first. Lean proves the direct count and rules out the printed six-decimal approximations as exact inputs. The two additional launches and the full count of three still need independent verification.

**Written arguments for review.** Once earlier alignments and binary encounters are allowed, the direct-collapse uniqueness question changes. The project studies the count of possible launches, including a proposed finite count at zero energy, families of nearly flat triangles with many launches, and bounds on how many alignments can occur before the final approach. It also studies which zero-spin motions avoid future alignment and how to prescribe the velocities of escaping bodies at infinity.

**Written arguments for starts on a line.** Fix the energy at zero or above. The draft counts separately the launches that stay on the original line and those that leave it. It predicts finitely many of the first kind, with exactly one avoiding all two-body collisions. For some orderings it predicts infinitely many of the second kind, even when a plane through the line is fixed. In those orderings, small deviations from a line are predicted to make the count finite, with logarithmic growth as the triangle flattens. This concerns collapse after any number of alignments. The direct-collapse theorem starts from a triangle and excludes previous alignments.

## 3. Can we predict through a collision?

**Lean proof.** At a collision of two labeled bodies, the rule here preserves internal energy and the limiting direction from one body to the other. The center of mass and the remaining body must have derivatives through the encounter. [Every admissible flight](Spatial.md) with the same initial data agrees, including at contact. The proof covers either direction of time and any sequence of colliding pairs. You can also [start at contact](../ThreeBody/SpatialBinaryStart.lean#L27) with the appropriate data.

**Lean proof and separate tests.** The [series](Series.md) calculates positions at a chosen time by trapping it between two clock readings. In each of [three exact examples](../ThreeBody/SpatialCaseProof.lean#L42) the series centered before contact recovers the state at contact. The [numerical tests](../checks/README.md#finding-positions-from-one-series) also check positions on either side of contact.

**Clock bound in Lean.** With nonzero angular momentum, the starting data [bound the amount of auxiliary time](Horizon.md) needed to reach a chosen physical time. This gives a [finite budget for a single position query](Plan.md) at any positive tolerance. Even in the seven-pass case the bound is far too large to use directly.

**Earliest triple collision in Lean.** At negative energy, a [lower bound with an exact equality test](RadialTime.md) applies even after a two-body collision. If both scaling tests pass, it gives the whole interval of motion. Otherwise the system lasts strictly longer than the bound. [The executable test](RadialTime.md#testing-rational-inputs) decides the boundary case for rational inputs.

**Zero angular momentum in Lean.** An [exact check](Safety.md) can certify that a given time lies within the motion. A positive lower bound on the total size for the interval from the start to that time gives a finite search budget. The check does not always succeed.

**Passing through a collision in Lean.** In [three families](Impact.md), the solver starts with all three bodies apart and recovers their positions at a known collision. We [ran all six paths through contact](Passage.md) and checked positions as the pair separated, with both directions of time represented.

**Many queries in Lean.** One [table of coefficients](Reuse.md) covers every time in a prescribed window at a given tolerance. Repeatedly halving the search interval leaves just four candidates to test, even with error in the clock readings.

**Short steps in Lean.** A [sequence of short series](Steps.md) controls the error after every restart. In a twenty-step comparison the sufficient term count for 80 bits of state accuracy falls from more than 135 billion to 1,820. The physical time reached depends on the motion.

**Executable Lean arithmetic.** [Lean computes the series coefficients](Arithmetic.md) from the transformed starting state and system parameters. In the exact fraction tests on four starts, all 936 entries through order eight agreed with an independent calculation.

**From one row to the answer.** The [integer interval program](Dyadic.md) generates its own coefficient table at each level. All twelve position forecasts passed an independent check. These tests include three starts at contact.

**Executable Lean search.** When supplied with sufficiently accurate coefficients, [the search](Search.md) chooses a bracket and certifies the resulting positions. For the four examples above it found all twelve requested times. A [finite run](../ThreeBody/SpaceSearchBounded.lean#L25) can also end without an answer.

**Computation.** In the spatial example two bodies meet at exactly $`t=1/4096`$. A separate construction supplies the exact collision time as a check. The solver starts with ordinary incoming data. It gives intervals enclosing the positions before the collision, at the collision and on the outgoing branch selected by binary regularization. An ordinary velocity for the colliding pair at the instant of contact is not part of that claim.

**Draft and computation.** The [polynomial construction in the draft](drafts/global_flow.md) uses a different clock and normalization from the Lean proof. The duration in the new variable can be infinite while only finite time passes on the physical clock. To turn that representation into a useful prediction we need to bound how much transformed time and how much precision a particular request requires. A proof for the transformed equations alone cannot answer that.

**Computation.** For two equal-mass collapse tests the solver enclosed the exact answers $`1/3`$ and $`\pi/4`$. The second run had a promised upper time. Tests with a changing unequal-mass triangle use separate series calculations to check the remaining time. Passing through an isolated two-body event and choosing what happens after three bodies coincide are physically distinct questions.

**Could a near miss tell us what comes out?** A [proposed matching argument](LineupSequences.md#what-this-means-for-a-triple-collision) allows several outgoing motions to approach the same incoming collapse. Fixing the energy, limiting shape and orientation may still leave a choice.

## 4. What happens after repeated close encounters?

**Computation.** Consider the following spatial input with $`G=1`$.

* **A** has mass 3, position $`(1,3,0)`$ and velocity $`(10^{-6},0,10^{-3})`$.
* **B** has mass 4, position $`(-2,-1,0)`$ and velocity $`(-7.5\times10^{-7},0,-2\times10^{-3})`$.
* **C** has mass 5, position $`(1,-1,0)`$ and velocity $`(0,0,10^{-3})`$.

Find every local minimum of a pair’s separation strictly below 0.6 at times strictly between 0 and 12. The [Lean program](Encounters.md) and two recorded interval calculations agree on the following seven events. The numbers below are rounded to six places.

| Time | Pair | Closest separation |
| ---: | :---: | ---: |
| 1.879348 | B–C | 0.009705 |
| 3.024215 | A–C | 0.571449 |
| 3.800511 | B–C | 0.061151 |
| 6.897699 | A–C | 0.103244 |
| 8.759772 | B–C | 0.008528 |
| 9.962827 | A–C | 0.461677 |
| 11.611852 | B–C | 0.165602 |

[See the graph and all three final positions](Twelve.md). The [counting theorem](../ThreeBody/SpaceNewtonEventResult.lean#L64) also shows that there were exactly seven distinct visits below 0.6, each with one pair and one minimum. A [second calculation](Twelve.md#how-we-checked-the-seven-passes) used the same position polynomials and recomputed the forces and error bounds.

**Beyond time 12.** The pairs continue taking turns until visit 20. Visits 20, 21 and 22 are all A–C. The [longer calculation](LongRun.md) covers 27 visits with 1,888 steps. B and C come closest at time 15.82994, separated by about 0.000415. [Inspect the proof](../ThreeBody/SpatialLongConfirm.lean#L51) · [Reproduce the checks](../checks/README.md#checking-the-longer-trajectories)

**Time spent close.** The [entry and exit calculation](Crossings.md) finds 54 crossings of the threshold. A and C spend about 3.134 units of time below 0.6 and B and C about 2.102. The [proof](../ThreeBody/SpatialTimingResult.lean#L49) rules out additional contacts with the threshold between visits.

**Why passing between samples matters.** A close pass can last less time than one step of the calculation. The solver puts bounds on the separation throughout each step. This lets it check whether the bodies came close and moved apart again between the two ends of that step. Two runs used 72 and 144 steps. Both found the seven events above.

**Can we reuse that work?** Keep the same masses and starting positions. Multiply all three starting velocities by the same number from $`-2`$ to $`2`$. At zero the bodies start from rest. At $`-1`$ they start in the opposite directions. At $`1`$ we recover the example above.

A [single 480-step calculation](Ribbon.md) checks every multiplier in this range. The bodies make seven passes in the same order with the same pairs. The fifth is always closest. Evaluating all fourteen time and distance formulas takes 168 multiplications and 168 additions, plus scaling and calculation of error bounds.

**What Lean checks.** The [full-range proof](../ThreeBody/SpatialRibbonResult.lean) links the accepted data to every real trajectory in the experiment. The [table](Seven.md) gives the order and the closest pass. At the original input the [separate comparison](../ThreeBody/SpatialNominalResult.lean#L49) places each error below one sixth of the stated allowance.

A [narrower test](Predictions.md) gives a tighter error bound. When the multiplier differs from one by at most $`500\cdot 2^{-144}`$, the error is less than one quarter of the allowance in all fourteen comparisons.

**How far can the inputs change?** With [independent changes to all 22 inputs](Transport.md), seven visits persist through time 12 up to a change of $`2^{-41}`$ per input. A longer run at $`2^{-62}`$ preserves all 27 visits. The [independent checks](../checks/README.md#tracking-signed-errors) cover specific trajectories. The guarantee for the full range comes from Lean’s proof and the accepted steps. For [higher accuracy at the final time](Families.md), we also checked two smaller ranges.

At the wider limit of $`2^{-16}`$ per input, [Lean rules out triple collision](Seven.md#independent-changes-to-the-inputs). A draft proposes seven visits in this wider range with 864 steps in a different clock. The physical bounds in that estimate still need verification.

**Lean and exact arithmetic.** Given certified intervals, the [conditional work proof](EncounterBudget.md) covers ambiguous signs in a search for the minimum. At 40 bits of requested accuracy the proposed 864 steps require 828,364,320 coefficient products and at most 1,194 state evaluations. An [independent check of the supplied coefficients](Seven.md#reproducing-the-coefficient-checks) confirms that the reported bounds imply a gap of more than three quarters of a time unit between successive encounters across the 22 input intervals.

**Longer calculations.** Following the signs of changes in the trajectory helps limit the growth of error estimates. The numerical study reports 13 qualifying passes in 24 units of time and 27 in 49 units. At the ninth pass the distance drops below 0.000415. These longer integrations have no Lean proof here.

**What remains open?** The 864-step estimate for independent changes of $`2^{-16}`$ still needs verification. An unfamiliar system could have a different number of encounters. We do not know how to predict a practical budget from arbitrary starting data alone.

**When can we skip ahead?** A different experiment puts the third body so far away that the inner pair completes billions of revolutions before it feels much of a disturbance. The [repeatable calculation](Prediction.md#a-pair-with-a-very-distant-third-body) counts 699,970,842,190 close approaches in each of two examples. The seven-pass system changes partners, so it needs another method.

## 5. How much can one measurement reveal?

**Lean checked.** Compare two ordinary launches, even with different masses. [One finite order of differentiation](FiniteRecord.md) suffices to decide whether the size records will ever differ. Matching records force identical lifetimes and collision dates. This leaves open how short the list can be and when it recovers the full state.

**Lean checked.** [One finite bound](AllOrders.md) works across ordinary times and binary collisions. If every finite beginning of a proposed collision record can be realized, one motion realizes the entire record.

**Lean checked.** If the solution lasts forever, [the growth of the moment of inertia](FinalMotion.md) determines its type of final motion. This requires limits of a scalar record. The tests for recovering a state from a short record below address a different question.

**Lean checked.** The classification tolerates [timing and measurement errors](SizeSamples.md). Comparing [two intervals of different lengths](EnergyRecord.md) in a more precise record can also identify the energy and the limiting separation of an escaping pair up to a mass factor. Both right triangles and an example with repeated collisions satisfy the hypotheses.

**Lean checked.** For a bounded pair, the [periodic prediction](SlowPair.md) even covers a departing body whose speed tends to zero. [The inverse theorem](Weigh.md) identifies all three masses in the two right triangles and a repeated-collision example, given the total and gravity. It leaves the two members of the pair interchangeable.

**Lean.** Fix the initial triangle, masses and center motion. When we know the bodies will collapse without lining up earlier, [two exact derivatives of squared size](Measurements.md) identify at most one initial velocity triple and time. A single derivative can suffice under additional conditions.

**Lean proof and program run.** In the one-parameter experiment [any two exact readings](Secants.md) determine the speed multiplier if the other inputs stay fixed. Even a perfect single reading can be ambiguous. With [rounded readings](Recovery.md), at least $`2k+2`$ entries suffice if up to $`k`$ can be wrong. The estimate includes an error bound.

**Conditional Lean result.** Recovering more unknowns from [the same fourteen kinds of measurements](Measurements.md#recovering-a-state-from-close-passes) requires stronger assumptions. Given derivative bounds for all 91 ways to select twelve, two measurements can be missing or one can be wrong. The exact arithmetic check covers the stored numbers. Verifying those derivative bounds on the actual motions is a separate task.

**Written arguments and exact arithmetic.** The scalar observable is the moment of inertia about the center of mass, a mass-weighted measure of the system's spread. Its rate of change tells us whether the triangle is getting larger or smaller. Higher derivatives can carry information about shape and velocity.

The July calculation tested whether a short list of derivatives serves as a system of local coordinates when certain conserved quantities are fixed. Exact nonzero determinants certify rank at example points. In those regular cases the inverse-function argument distinguishes sufficiently nearby states once the relevant symmetries are removed. The early spatial test used derivatives through order six, and the planar one through order four.

Further work examined unknown masses, ambiguous symmetric configurations, sensitivity to noisy observations, and reconstruction when a generic binary collision is visible in the exact record. Recovering a state locally, identifying a state globally and predicting from that state are three separate problems. The figure-eight simulation at the start of the experiment tested numerical accuracy on a [known orbit](https://arxiv.org/abs/math/0011268).

**What happens when two bodies meet?** With the masses given, a [draft](SizeRecords.md#when-two-bodies-meet) proposes a general degree-20 bound and the [calculations](../checks/README.md#recovering-motion-from-size) test parts of the proof. With the masses unknown, [two orbits in Lean](LongMatch.md) agree through 23 even with energy and angular momentum given.

**How many input digits do we need?** A draft for unequal masses asks whether [size readings every six time units](SizeRecords.md#one-number-every-six-time-units) can encode any sequence of three symbols. Its proposed answer would force the precision of the starting velocities to grow with the number of readings in the worst case.

## 6. Which questions might require more information?

**Written arguments for review.** If input is a program that will give you as many digits as you request, an exact yes-or-no decision may be harder than computing an approximation. Imagine checking whether a number is exactly zero. Every finite string of zeros you see could be followed by a nonzero digit. To turn this observation into a theorem about gravity one must construct actual initial conditions whose outcomes encode that distinction.

A draft compares two outputs. The first is the entire path of the three bodies. The second is a single number that adds up the system’s squared size over time. Could computing that one number to any requested accuracy require as much information as computing the path? For this comparison only, positions are measured from the center of mass and recorded as zero from the instant of total collision onward. The zeros mark the end of the solution.

The project studies three separate requests. Does a collapse ever occur? Does it occur before a deadline? Can positions be computed at a requested time that might equal the final instant? The [drafts on escape and return](Prediction.md#what-happens-much-later) and [the information in an exact record](drafts/arbitrary_records.md) study how those limits change with the requested answer, especially at negative energy. Their lower-bound arguments need specialist scrutiny. Claims about an unlimited stream of input digits do not by themselves establish an impossibility for a finite list of exact rational inputs.

## What would count as a general solution here?

1. **Decide what is known at the start.** An exact fraction, a stream of increasingly accurate digits and a laboratory measurement give different information.
2. **Guarantee the accuracy of a prediction.** Follow the bodies through isolated two-body collisions and bound the work needed to reach the requested time and accuracy.
3. **Decide whether all three will meet.** Account for starts that expand before collapsing, line up repeatedly or pass through earlier two-body collisions.
4. **Specify what happens after total collapse, if required.** That takes an additional physical law.

The most useful review now would connect the formal statements to the intended mechanics and test the remaining written claims against the literature. A single missing hypothesis can change the scope of a result.
