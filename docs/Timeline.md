# Timeline

[Project](../README.md) · [Research map](ResearchMap.md) · [Lean verification](Verification.md) · [Calculation packages](Archives.md)

## 2026

**July 16 · Codex, `gpt-5.6-sol`**<br>
Design of the test prompt and ways to check an answer.

**July 16–21 · ChatGPT**<br>
Simulation of the [figure-eight orbit](https://arxiv.org/abs/math/0011268). Exact arithmetic tests of what changes in the system’s [overall size](ResearchMap.md#5-how-much-can-one-measurement-reveal) reveal about its motion.

**September 6 · ChatGPT**<br>
Extension to unknown masses, different starting states that give the same measurements, and the effect of measurement errors.

**September 9 · Codex, `gpt-6-astra`**<br>
Checks of the earlier calculations, reconstruction for symmetric and collinear motion, and a solver for a [two-body collision in the plane](ResearchMap.md#3-can-we-predict-through-a-collision).

**September 9 · Gemini text-to-speech**<br>
Narration of the explainer about measuring the system’s size.

**November 18 · Codex, `gpt-6.2-sol`**<br>
Three-dimensional collision tests, including positions at the instant of collision, and estimates of time remaining before total collapse.

**November 18–19 · Codex, `gpt-6.2-astra`**<br>
Error bounds through [seven close passes](ResearchMap.md#4-what-happens-after-repeated-close-encounters), unequal masses collapsing while changing shape, and tests of starting velocities at different energies.

**December 12 · Codex, `gpt-6.3-astra`**<br>
* **Lean proofs.** [Direct collapse](DirectCollapse.md), [tests on starting velocities](StartingData.md), [first alignment](FirstAlignment.md) and the [Euler action criterion](Euler.md). Further proofs cover [measurements](Measurements.md), [seven close passes](Seven.md) and a [conditional bound on the work required](EncounterBudget.md).
* **Research drafts.** [Prescribed sequences of lineups](LineupSequences.md), [almost symmetric flybys](AlmostSymmetric.md), [the number of launches at negative energy](NegativeEnergy.md), [longer forecasts](Prediction.md) and [recovery from a record of the system’s size](SizeRecords.md).
* **Calculations.** [Reproducible examples and inequalities](../checks/README.md), including [a nearly symmetric flyby](AlmostSymmetric.md#an-example-with-exact-starting-data), [two specific systems for the lineup problem](../checks/README.md#checking-prescribed-lineups) and the timing bounds for [a sequence of size readings](SizeRecords.md#one-number-every-six-time-units).

**December 13 · Codex**<br>
[Which body ends up in the middle](FirstMiddle.md), [recovery of a fall from its first lineup](BrakeMap.md) and [a comparison of time limits for moving bodies](LineupTime.md). Lean checks include [existence and uniqueness for every binary first lineup](BinaryLineups.md), continuity in both directions across collisions and [a first lineup while all three distances increase](MovingLineup.md). Further results cover [lineups that no such fall can reach](MissingLineups.md) and [the unique history of a triangle observed at a given time or energy](Snapshots.md). The [three boundary curves](LineupBoundary.md) describe precisely the lineups we can approach arbitrarily closely without ever attaining them at the given energy. For each choice of middle body and ratio of the two gaps, [one limiting span](OneCutoff.md) separates the possible lineups from the impossible ones. The [time and energy theorem](ArrivalTimes.md) gives the full range of both quantities for every observation after release through first alignment.

[The close-pair calculation](ClosePair.md) gives the first three powers of the spacing near the binary end of a boundary curve, and the rates at which the size and time limits change there. Lean checks the equations and the limits. A separate interval calculation checks the predictions for three choices of masses.

For [a falling triangle with one distant body](Angles.md), Lean checks the uniform angle law, the change in alignment time, and the unique angle that produces a collision. I also checked how a small error in that angle leaves a gap that can shrink as the twelfth power of the separation ratio. Two starts that put different bodies in the middle give a limiting gap ratio of 49.

I also formalized [a counterexample to Question 3](AlmostSymmetric.md). For any chosen tolerance, a [whole neighborhood of starting conditions](../ThreeBody/EscapeFamily.lean#L37) works at the prescribed energy. The same positive lower bound on separation holds throughout that neighborhood. The [specific fractional example](AlmostSymmetric.md#an-example-with-exact-starting-data) uses a separate calculation.

I checked [how far a motion in space continues](Spatial.md), including the positions at a collision of any two bodies. I also checked the reverse step. Every physical path satisfying the collision rules comes from the equations used in the proof.

I used Lean to check [a series for that whole motion](Series.md), including a finite test for the error in the positions. I ran [four numerical examples](../checks/README.md#finding-positions-from-one-series) to check the arithmetic and the search for the requested time.

I also ran [the Lean search](Search.md) on rounded coefficients from those four examples. It found the twelve requested times without the reference intervals, including all three exact collisions.

I used Lean to check how [rounding errors accumulate](Steps.md) as the center moves. Two numerical methods agreed on 160 steps. I checked the positions at three known collision times from ordinary starts.

I used the starting positions and velocities to [bound how much time passes on the solver’s clock](Horizon.md) when angular momentum is nonzero. The estimate covers collisions of any pair. I evaluated it on the seven-pass example to see whether it gives a useful forecast of the work.

I then [bounded the number of series terms](Plan.md) for a single position forecast from the same starting data. For the seven-pass input the step limit has 4,682 digits.

I ran the [Lean coefficient generator](Arithmetic.md) on four starting states. I compared the fractions it returned with a separate calculation from the Hamiltonian. All 936 coefficients agreed exactly.

I then [ran the whole search from four transformed starting states](Dyadic.md). Lean calculated its own coefficient tables. A separate interval calculation confirmed all twelve forecasts, including the three instants of contact.

I connected the [physical starting data to the final positions](Cartesian.md). The Lean program returned the same fractions in both search modes. An independent check based on Newton’s equations passed for each of the 36 position vectors. I also checked in Lean that the program [will finish at time 12 for the seven-pass input](Cartesian.md#the-seven-pass-input).

I checked that a [single table of coefficients](Reuse.md) can answer any number of time queries in a chosen interval. On the seven-pass input, each query takes 19,651 comparisons to narrow the choice to four intervals. The guaranteed table is still far too large to build.

I ran the [shared table program](Reuse.md#running-a-smaller-table) on 19 short forecasts. The two most distant queries used series centered on opposite sides of the starting point. All 57 positions passed a separate check.

I added an [exact check on the requested time](Safety.md). It guaranteed 67 forecasts with zero angular momentum among 274 test queries. A separate calculation using fractions agreed with the program on all 274, including four exact ties.

I checked [six starts near a collision](Impact.md), one on either side for each choice of pair. Lean proves that the starting positions and velocities determine the correct impact positions at the supplied time. [All six forecasts](Impact.md#returning-to-contact) returned positions within the requested distance of the known answers. I then [followed all six paths across contact](Passage.md) and checked where each body was as the pair separated. I also tested a [second method](Crossing.md#testing-the-round-trip) that reuses one set of tables.

I worked out an [earliest possible time of collapse at negative energy](RadialTime.md) and checked exactly when the bodies reach it together. Two starting states on a line share the same time estimate. One collapses at that instant and the other continues. I checked [both conclusions in Lean](../ThreeBody/SpatialEndpointTwins.lean#L39) and added an [exact test for rational inputs](../checks/README.md#testing-the-collapse-time).

I also found [two bounds for the time of a triple collision at zero or positive energy](PositiveTime.md). Lean checked exactly which motions can attain each bound. I compared the series with a separate calculation of the fall time in 128 examples.

I combined the [tests for the earliest possible collision](Endpoint.md) into one program. I checked it on 773 starting states, including examples exactly on the speed and time boundaries.

I used the upper bound to [test the whole future with a single forecast](Future.md). At zero or positive energy a successful forecast through the deadline rules out any future triple collision. I checked the two new commands on 495 sets of starting data.

I [ran a Newtonian calculation through time 12](Twelve.md) for the seven-pass example. The Lean program accepted 478 steps and [checked the exact count](Encounters.md). I repeated the calculation at higher precision to check all seven times and distances against the predictions. An independent calculation recovered the same seven visits from the position curves.

I made [two examples small enough for Lean’s kernel to evaluate in full](KernelRuns.md). One starts from the seven-pass data and stops at time 0.1. The other sends one body past two others and counts both encounters.

I followed [the same three bodies through time 49](LongRun.md). They made 27 close passes. The ninth took B and C about twenty times closer than any pass in the first twelve time units. I checked all 1,888 steps in two ways and compared the results with an independent calculation of the forces and error bounds.

I checked [when each close pass starts and ends](Crossings.md). That put the total time the pairs spend close together between 10.68555% and 10.68556% of the 49 time units.

I tested [families of starting points](Families.md) by letting each of the 22 inputs change independently. I could still account for all 27 visits if the changes were small enough. For this calculation, even the wider of the two input ranges was much narrower than ordinary measurement precision.

I tested [seven predictions of time and seven of distance](Predictions.md) as the starting velocities varied together. The [full test](Ribbon.md) covered every multiplier from −2 to 2, including rest. I could then [estimate the multiplier](Recovery.md) using any two readings or a report with six errors among fourteen. I then checked how the errors change between two launches. That gave [exact identification and the limit on missing and incorrect measurements](Secants.md) for a fixed experiment.

I tried [keeping the signs of errors](Transport.md) as the bodies move. That let me check the same sequence of seven passes with much larger changes to all 22 inputs. A second test covered 27 passes.

**December 14 · Codex**

I took the [seven-pass experiment](Ribbon.md) in two directions. For the whole range of launch speeds, [any two exact readings](Secants.md) identify the launch when the remaining inputs stay fixed. One reading always leaves some ambiguity.

I also followed the [exact release from rest](Burrau.md) through time 72. The Lean program accepted all 3,896 steps. From there a proof using energy, acceleration and torque rules out a return of the lightest body or a collision within the pair. I checked the finite part again with a [separate integer program](../checks/burrau/README.md).

The same Lean run covered a [tiny range of independent position and velocity errors](Burrau.md#what-changes-if-the-launch-is-imperfect). I used it to check that escape persists in three dimensions and to bound how quickly the escaping body approaches its final velocity.

I used two more integrations to check [how accurately the seven passes identify the launch](Refine.md). Even after replacing six of fourteen values, the test distinguished two multipliers $`2^{-90}`$ apart. I repeated it with every retained count from two to fourteen.

I then checked that the heavy pair [approaches a fixed ellipse](Ellipse.md), including how long it can take to get close to each part of the curve.

I allowed each nearby trajectory to pass the same point in the calculation at a slightly different time and bounded the total timing error. The [spatial calculation](Early.md) then covered independent changes of up to $`2^{-55}`$ in all eighteen starting coordinates.

I packed the numerical coefficients into large integers so Lean could [check all 3,896 steps in its kernel](Kernel.md). The [final theorem](../BurrauKernel.lean#L163) is written in the plane of the original triangle. It includes the exact launch, the equations of motion, escape and the absence of collisions at any time.

I then checked [two tests for permanent escape](Escape.md) that apply to any three positive masses. The [36–77–85 triangle](RightTriangle.md) passes both tests after a 410-step calculation. On the 3–4–5 orbit I also reduced the [upper bound on the time to visit every direction](Ellipse.md#why-two-units-suffice) from 151 to 2.

Next I used six fixed comparisons to [recognize escape](Detection.md) without choosing the parameters of the earlier tests. I checked [when they succeed on both triangles](Detection.md#two-right-triangles). On the 36–77–85 orbit they fail at time 67 and succeed at every time from 162 onward.

I then [ran the search from the starting positions and velocities](Detector.md). One example passed at launch. A second needed a later measurement. I also checked the [rates at which the escape velocity and the pair’s energy settle](PairEnergy.md).

I checked [how the orbit of the remaining pair keeps time](Kepler.md) for both right triangles. I also tested [a launch with infinitely many collisions](Ejection.md#infinitely-many-collisions). A second search recognizes the escape of one body even when the other two keep meeting.

I checked [a family with repeated collisions](Bounded.md) at negative, zero and positive energy. Then I tested [how far a single observation can go](Work.md), including a case in which the escaping body starts in the closest pair.

**December 15 · Codex**

I checked [the timing of close passes](Radial.md) even when the pair gets arbitrarily close. I also used [a family of sideways launches](Axis.md) to pin down how a near miss becomes a collision. That example let me test what changes when [a program supplies the speed](Names.md) to any requested precision.

I then looked for a launch where two bodies keep missing each other by smaller and smaller distances. Lean checked [a family with no collisions](NearMisses.md) and [the formula for how fast those distances shrink](Torque.md). Chazy and Lévy had already studied this behavior. I traced the [points that still need comparison](NearMisses.md#historical-scope).

I extended the construction to [unequal masses, arbitrary energy and motion in three dimensions](Integrals.md). I also asked how much those close passes could vary with the conserved quantities fixed. Lean checked [two bounds involving the seventh power of the starting gap](GapScale.md).

I went back to the two right triangles to ask what an observer on each body would measure. Lean checked [a whole interval of recurring speeds](Speeds.md) for each pair. I also compared the distinction between speed and distance divided by time with [Chazy’s and Alekseev’s accounts](Speeds.md#comparison-with-the-literature).

I then asked how precisely the equal-mass launch had to be set. I checked that [only one sideways velocity works](Tuning.md#why-the-answer-is-unique) in the stated interval and ran [fourteen examples](Tuning.md#run-the-examples) that calculate a first estimate directly from the launch data.

I checked what an observer measuring just the distance would see. Even though one body escapes, [its distance from a companion keeps decreasing and increasing](Reversals.md) in both triangles.

I followed the equal-mass launches on either side of the velocity that gives infinitely many shrinking near misses. Lean checked [which velocity causes a collision on each pass](Collisions.md) and [an example with rational starting data](Collisions.md#an-example-with-exact-starting-data) where B and C pass at less than $`10^{-18}`$ times their initial separation infinitely often.

I checked how precisely the velocity could be calculated from the [initial positions and a speed or energy](Wave.md). The Lean and Python programs agreed in [30 comparisons](../checks/shooting/README.md).

I found that the pair’s final signed angular momentum changes smoothly with the launch velocity, even where the bodies collide. Lean checked [how the derivative predicts three different distances](Sensitivity.md#the-three-distances).

I reversed the question and asked which velocities give a chosen gap. Lean checked [the count for a specified pass and for the limit](Aiming.md), including a separate example where both velocities can vary independently.

I calculated how quickly [the collision velocities crowd together](Spacing.md). A launch a little above their limit brings the bodies much closer than a launch equally far below it.

I extended [the calculation at launch](Spin.md) to predict the final rotation for a whole interval of starting velocities. I used it in reverse to find the two velocities for a specified distance on late passes, including how many digits need to be kept.

The same calculation now covers a sideways velocity drawn uniformly from an interval. [The chance of ever approaching within a small distance](Chance.md) follows a cube root law, even for the launches that stay clear of collisions.

For each velocity in that interval, [the proof identifies all closest passes](Closest.md). In some cases the pair never reaches its lower bound. In others two passes tie. Those ties give the greatest clearance between successive collision velocities.

The [first close approach](Waiting.md) has a predictable distribution in physical time. For small targets, reducing the distance by a factor of 64 roughly doubles the time needed to see half of the successful launches.

The [order-five calculation](Boxes.md) narrowed the number of collision velocities in a short interval to 21 or 22. It also gave a time window and a probability bound nearly 20,000 passes ahead, with the arithmetic checked in Lean’s kernel.

The [sampling theorem](Sampling.md) explains which changes to the way velocities are picked preserve the waiting-time law. A second sampling rule makes almost every successful launch succeed on the first pass as the target shrinks. Exact collisions still have probability zero.

I can also ask [when unusually close visits begin and end](Windows.md) for one launch at a time. At a quarter of the eventual closest-pass distance, the last visit time divided by the first tends to √3.

The [order-seven calculation](Precision.md) gives the exact count of 22, locates each of the 21 changes of closest pass and settles the midpoint example. I can now [try a different velocity reading](../checks/moments/README.md) and see how much the uncertainty matters.

How can I tell shrinking near misses from repeated collisions? With [one body escaping and a bounded pair](Recurrence.md), the answer is visible in the masses and starting geometry. The proof covers [a possibility Lévy raised in 1943](LongRange.md#what-lévy-suggested). [Holding energy and both momenta fixed](Recurrence.md#can-the-energy-and-momenta-settle-it) still leaves room for both outcomes.

The question about [the system’s size](SizeRecords.md) goes back to the beginning of the project. I now have [a Lean proof](FinalMotion.md) that long-term values of that single measurement distinguish all seven types of final motion. At zero or positive energy, [a pair returning below a fixed distance at arbitrarily late times](LateReturns.md) tells me which body escapes.

I wanted to know if holding the energy and momenta fixed would settle whether two bodies ever touch. With the initial expansion rate fixed too, I could [describe all the possible velocities](VelocitySphere.md) in one example. Only two lead to contact. I also found that [a program supplying the velocities](FixedData.md) can leave contact undecidable even if the velocities are rational and the approximations eventually become exact.

I looked for the least detail needed in a size record. [One integer per unit of time](SizeSamples.md) still distinguishes all seven outcomes. With [more precise measurements](EnergyRecord.md), the proof recovers the energy and the repeating pattern of the pair’s separation in both right triangles.

I found a [finite comparison for whole size records](FiniteRecord.md). For the three separate distances I could pin down the order. [A pair of launches](SideRecord.md#why-four-can-fail) agrees through four derivatives, and the fifth settles every case with the masses and gravity fixed.

Recording the three distances separately led to a [way to weigh the bodies at release](SixReadings.md). I tested the formula on both right triangles and on readings that no positive masses could produce.

I also checked what the single size graph reveals during a collision. In a [32, 8, 1 example](ImpactRecord.md), two local records suffice to recover the masses without a known total. A separate calculation gives the two contact times to high precision.

I found that [two derivatives leave at most two possible motions](SameMotion.md). Comparing all three graphs leaves just one up to a change of frame, except when an equilateral triangle keeps its shape and the rotation can go either way.

I asked how far we could get with just one graph. For two equal partners that keep colliding as a third body escapes, [the size graph identifies their entire motion](LateWeights.md), even when the other possible explanations can change all three masses.

For unequal partners, I had to tell which body approached from which side. [An eighth local quantity](OneGraph.md#why-the-eighth-quantity-helps) resolved that ambiguity in the recurring case. In [a launch with three unit masses](OneGraph.md#an-observation-window-you-can-predict), I could use any one future collision and guarantee an observation window from the starting data.

I also wanted to know what a measurement could tell me if I already had a list of possible explanations. With a finite list, [one well-timed reading](OrbitTest.md) can tell different size histories apart, even with small errors in both the clock and the reading. The proof leaves the tolerances unknown.

I wanted to know whether the eighth reading really carried new information. Lean verified [two ordinary launches](AxialContact.md#why-the-eighth-reading-matters) with equal first seven readings and different eighth readings. In a separate [three-mass example](AxialContact.md#three-different-masses), every future collision of the pair identifies the entire motion.

The next step was to find where that guarantee breaks down. The [mass-ratio boundary](AxialThreshold.md) is about 6.71935. I can give two systems just above it that have the same first collision time and agree on all eight readings, even though their size curves are different.

With the masses and energy given, I could ask a different question. What if the collision happens at an awkward angle? The [all-angle proof](AnyContact.md) uses derivatives through order 16 on a clock that slows down near the collision. In three dimensions it recovers even the starting velocities, up to the same frame and mass-preserving labels as the positions.

I wanted to know whether we really needed that much detail. We found [two launches that agree through order 15 and differ at 16](SharpOrders.md#when-the-masses-are-known) for any choice of masses and energy. Returning to unknown masses, the [cutoff for eight readings](SharpOrders.md#when-the-masses-are-unknown) turned out to tell us when we needed to look one order beyond 13.

I then asked what happens when none of the masses are known. At order 16 with energy and angular momentum given, we could [narrow the possibilities to two](TwoOrbits.md) at every angle. We also found a pair of genuinely different systems that reach this limit. Both have a third body that gets away.

The next question was whether one more derivative would tell the two apart. We found [an exact test](AngleTest.md) using six numbers from the graph and the two conserved quantities. It works even when we have no observations of the angle at the collision.

We then found [two sets of masses](CollisionData.md) with the same energy and angular momentum that give the same size record through order 19. The first difference shows up at 20. We also worked out how to test whether a proposed record through that order comes from a real collision.

We found [a family of collisions](SharpAngles.md#why-order-16-can-miss-a-difference) for which order 16 leaves two orbits and 17 gives one. When the two colliding bodies have equal mass, the size record also tells us the energy at a [sharp order that depends on the third mass](SharpAngles.md#when-the-colliding-bodies-have-equal-mass).

We showed that [one finite comparison](AllOrders.md) works at any time, even at the instant two bodies collide. We also proved that if every finite beginning of a proposed collision record can occur, one actual motion can produce the entire record.

We found that [a pair of nearly equal masses and a pair with a ratio above 100,000 to 1](LongMatch.md) could leave identical measurements through order 23. We worked out how accurate a measurement would have to be to tell the two predictions apart, including what happens exactly at the limit.

When we let the energy and angular momentum vary, we found [two motions with opposite signs of energy](HiddenEnergy.md) that give the same measurements through order 25. We also proved how the first difference between any two size graphs determines the precision needed to tell them apart over a short interval.

We found [three orbits sharing one collision record](ThreeChoices.md#three-orbits-fit-the-same-collision-record) even with the energy or the angular momentum given. We then studied how to tell known predictions apart. Two readings suffice over a short interval if the error bound is known. If I have to schedule the readings before I know the instrument’s accuracy, it can take three.

I wanted to know whether there was any limit on the possible motions if all we had was the size graph near one collision. [Order 15 can leave infinitely many](FiniteOrbits.md). Order 16 always leaves at most 120. Once we have those coefficients exactly, a single nearby measurement can settle the whole size history if it is accurate enough.

I was curious how many of those 120 possibilities could actually occur together. [We found five that match through order 17 and three through order 19](MoreOrbits.md). We also found a pair that agrees through 19 even with exactly the same three masses.

We could then ask if the next coefficient would break every tie with the masses known. [It does](Twenty.md). I can now say exactly how far we ever need to go in that case, even when the energy, angular momentum and identity of the colliding pair are all missing.

I wanted to know when we could stop earlier. [Two simple checks](FreeDirection.md) tell us which order-15 records still leave a whole interval of possible values for the next coefficient.

What if I could choose the next measurement based on the answers so far? [Nine are enough to leave a finite list](NineNumbers.md) without knowing the masses. With only eight, that freedom still leaves infinitely many possibilities in the worst case.

I then looked at what the two motions that agree through 19 have in common. [Three numbers in the graph](Reversal.md) decide whether the whole orbit has time symmetry. With the masses and gravity known, every orbit that fails the test is unique by order 19.

With all four possible orders accounted for, I could put the test into [a calculator](MassTest.md). The three masses alone determine how far we need to read in the worst case.

Next I asked how many separate questions I needed once I knew the masses. [Six coefficients](SixNumbers.md) narrowed the answer to 24 motions. I could get all 24 with any three distinct masses. A single extra size reading can pick out the right one, and the proof tells me how the required precision changes as I move closer to impact.

I tried replacing that last size measurement with one more coefficient. [Four motions can defeat every choice](ThreeNumbers.md#why-the-last-measurement-matters) after those six readings. I also found that [three coefficients are necessary](ThreeNumbers.md#why-two-can-fail) to test time symmetry without knowing the masses, even if I choose each order after seeing the previous answer.

I went back to the question of deciding triple collapse from the starting velocities. I got an [example where all three come within five millionths of each other](NearCollapse.md) and never collapse. I also found a limit on what I can decide if I get the velocities one approximation at a time, even when those approximations eventually become exact.

I wanted to know why I could find examples needing orders 16 and 18 with a calculator but never the other two orders. With the lighter masses fixed at 41 and 59, [exactly three choices of the third mass require more than 18](ThreeRatios.md) when it is the heaviest. Each is irrational. No split of the two lighter masses gives more than three.

I then looked at the point where the answer changes from 16 to 18 for those rational inputs. [That number has algebraic degree 29](TwoSigns.md). I can tell which side a fraction lies on with the signs of two polynomials. A single sign fails somewhere on the full range, no matter how high the degree.

I tried giving the calculator a measurement with an error bar. [How accurate does the measurement have to be?](MassPrecision.md) For a fixed denominator limit the answer comes down to two fractions. They lie on opposite sides of the threshold and no other allowed fraction fits between them. A reading halfway between them can fit either one.

When I changed the two lighter masses from 41 and 59 to 42 and 58, the three exceptions disappeared. [Two cutoffs explain exactly when the count changes](LightSplit.md). While checking how accurately I needed to measure the smaller share, I found an example where rounding to one more binary place made two different answers look identical.

I went back to the split of 41 and 59 and tried rounding the heaviest body’s ratio. With the denominator capped at two million, I could use 34 binary places or 41, but any of the six in between could fail. [The calculator now lists every precision that works](Rounding.md) for any denominator limit.

I wanted to know where order 16 stops working for any choice of masses. [The answer depends on how the two lighter bodies divide their combined mass](Thresholds.md). On a total of 1,000, moving from 495 and 505 to 496 and 504 changes the answer for a heaviest mass of 15,000. Lean proves this kind of one-unit change occurs for every sufficiently large total at the same ratio.

The [first split that needs a longer record](CriticalMass.md) turned out to be unique. The smaller body gets about 48.62% of the lighter pair’s total mass. I tried dividing a million units between them to see how quickly the number of splits needing 18 grows as the third body gets heavier.

For three heavy masses, I got counts of 6, 78 and 214. [Lean checks those counts](MillionSplits.md) from just four boundary cases per mass. I then added a [search](GridSearch.md) that finds those boundaries in at most 34 tests without any starting guesses.

I also wanted an exact description of the threshold. [Lean connects it to a degree-401 polynomial](CriticalAlgebra.md). The share of the lighter mass has degree 802. Neither number has a formula using rational numbers, arithmetic and roots.

I went back to the seven close encounters and checked the arithmetic behind all [91 ways to keep twelve of the fourteen readings](ReadingTable.md). Lean proves the recovery result for the quadratic model. The real motion still needs separate bounds on the derivatives.

## Lean proofs

* [Euler action criterion](https://github.com/flyryan/three-body-lean/tree/0e5b0986aa28c19a9b3ab7ec6e1da8f7b009f248)
* [Finite first alignment and uniqueness](https://github.com/flyryan/three-body-lean/tree/33efcd3332c01d2bef8eefc7ef061c9ac815e9bb)
* [Existence for every first alignment, including binary collisions](https://github.com/flyryan/three-body-lean/tree/3b9c33f63f3d45191d4598aa9a811d7e21ce289f)
* [Continuous map of the entire shape disk](https://github.com/flyryan/three-body-lean/tree/ae057bebb570454cb20c74bfc4bcf713c158de8e)
* [Direct collapse and the two-measurement uniqueness theorem](https://github.com/flyryan/three-body-lean/tree/e44e0741bbdbfa4a0c149c9392578d21f7526691)
* [Existence and continuity of the direct launch at any positive time](https://github.com/flyryan/three-body-lean/tree/6fcedf68f91e4022a6389a05d2cd74867067b7c7)
* [Unique launches at nonnegative energy and multiple launches just below zero](https://github.com/flyryan/three-body-lean/tree/0ad66126af17c7b7b8039aeee1be914770c18751)
* [Direct launches in all three physical positions and velocities](https://github.com/flyryan/three-body-lean/tree/eafcec2cb1fa0987cedd016ff27513fb03510aaf)
* [First lineups defined by side lengths for arbitrary equal masses and gravity](https://github.com/flyryan/three-body-lean/tree/6d6103d437179c68246c8d7a34cdfd3ce3c2cf57)
* [Interval checks and a conditional count for seven close passes](https://github.com/flyryan/three-body-lean/tree/2cd926fa2d2659f0408601234b6eb8dea1896e0e)
* [Tests on starting velocities, collision times and the effect of rounding](https://github.com/flyryan/three-body-lean/tree/7729b29cb4f1058aa5268e9645d05cec0d1dc276)
* [Uniqueness from two measurements of direct collapse, conditional recovery and search costs](https://github.com/flyryan/three-body-lean/tree/a13ac8a3e4607c41ef988d5383b04cd0ac18a960)
* [Kernel proof of collision-free escape from Burrau’s exact launch](https://github.com/flyryan/three-body-lean/tree/0d55435931618f1c0224cbcba84994695302b3e6)
* [Limiting Kepler orbits for both right triangles and the negative-energy search allowing repeated collisions](https://github.com/flyryan/three-body-lean/tree/a15c4ca63dc618e98f78497f7b72dfaba04a2f2e)
* [The all-energy bounded-pair search and the optimal cutoff for one escape test](https://github.com/flyryan/three-body-lean/tree/8906d4c143361e0e2129d6192abbe3095c0c59f2)
* [Periodic limits, close passes and the collision decision problem](https://github.com/flyryan/three-body-lean/tree/8fc2e5ac2609f15a016d4c7c9128046569febb0f)
* [The equal-mass near misses and the leading torque formula](https://github.com/flyryan/three-body-lean/tree/e7578150a34d6e72b385d75dc39d258063363301)
* [Fixed integrals and seventh-power bounds for arbitrary masses](https://github.com/flyryan/three-body-lean/tree/c11b25a0c7b9da22d174eac102f479fed62ab92a)
* [Recurring speeds and the two right triangles](https://github.com/flyryan/three-body-lean/tree/6e4a8be164c8f39257bffa279c312830102b036f)
* [The unique sideways launch and fourteen examples](https://github.com/flyryan/three-body-lean/tree/2d6d4fff5cfd84f35fd14c29c426b08772ae886c)
* [Repeated reversals during permanent escape](https://github.com/flyryan/three-body-lean/tree/65887e9a7e8c0048109b23649b395d705d375fd2)
* [One collision launch per pass and the closest distance at every other launch](https://github.com/flyryan/three-body-lean/tree/8aa7caee00e6a8acc92c499450958ce50d445d09)
* [A velocity calculation with an error bound over the entire future](https://github.com/flyryan/three-body-lean/tree/e9894f3d81df4f851d52b8f094ea820ca19f2998)
* [The derivative at collision launches and the three distance laws](https://github.com/flyryan/three-body-lean/tree/86c6f58de373ad54382872d9d21e3b7d6f88c8f2)
* [Two velocities for a chosen distance and a checked rectangle of starting speeds](https://github.com/flyryan/three-body-lean/tree/8ff1e9cb1370f449c35ea94a8282d867ae285556)
* [The spacing of collision velocities and the two sides of the limiting launch](https://github.com/flyryan/three-body-lean/tree/6095aaf4399dbcbd801f591e365bb5cc6de5390b)
* [Predicting final angular momentum and allowing for rounding](https://github.com/flyryan/three-body-lean/tree/82b259bdd04fc3f2a2362528021de9ce8060295e)
* [The cube root probability law for close passes](https://github.com/flyryan/three-body-lean/tree/e898d7e77fed5b4a82e0f1d760aaec3134b6ea24)
* [All closest passes and the best clearance between collisions](https://github.com/flyryan/three-body-lean/tree/28cdc8fd3513bb79c6ac94b29e7e6691f28afddc)
* [The wait until a rare close approach](https://github.com/flyryan/three-body-lean/tree/4d65a19838220ebca8148f3dbeb2e666dd2a5f22)
* [Checking the launch, the collision count and a finite probability bound in the kernel](https://github.com/flyryan/three-body-lean/tree/6dfb09e97da43050c5602a24393f19eee00e86fa)
* [The effect of bias in choosing a velocity](https://github.com/flyryan/three-body-lean/tree/ad0e449c0d7f7fc512eb90b75f60eb07caddf4cd)
* [First and last visits below a fraction of the late gap](https://github.com/flyryan/three-body-lean/tree/3f8f8c88f866f6b5adcb23454029163a5f1a1889)
* [The 22 collision velocities and forecasts with uncertain inputs](https://github.com/flyryan/three-body-lean/tree/df218848bb7e6ba8a240ebd35ace124e0742383d)
* [Repeated collisions and exceptional near misses](https://github.com/flyryan/three-body-lean/tree/c3f8c5eade800f575436ca88d1d462a9fa62f8fb)
* [All seven final motions from the system’s size and a test for late returns](https://github.com/flyryan/three-body-lean/tree/9c28a344feee24f04783dfb46fcebb48a0840998)
* [Two colliding launches on a velocity sphere and a limit on deciding contact](https://github.com/flyryan/three-body-lean/tree/7de9d777c2a9696759c881ae94232fc5896d42da)
* [Whole-number readings, energy and the separation of an escaping pair](https://github.com/flyryan/three-body-lean/tree/0a31a5dfb32ea2491cca82d1f299a9b719d67917)
* [A finite comparison of size records, lifetimes and binary collision dates](https://github.com/flyryan/three-body-lean/tree/1ff74014cdcae28622c6a9e8f105c6e9060622ba)
* [Recovering three masses and predicting a pair during slow escape](https://github.com/flyryan/three-body-lean/tree/9190f5d5c00133c7a66fa36fea68940cc54b8d97)
* [A sharp fifth-derivative test for all three distance graphs](https://github.com/flyryan/three-body-lean/tree/f2ab5cf3a26169446382b120836a5f3cb050478e)
* [Finding the mass at each corner from six measurements at release](https://github.com/flyryan/three-body-lean/tree/c2a7afa84bac52b92af0f122c43170c5203f491c)
* [The information in binary contacts and a 32, 8, 1 example](https://github.com/flyryan/three-body-lean/tree/4fa3041ac9c899fbc83a5885e265b79755b9f17b)
* [Counting motions from their three distance graphs](https://github.com/flyryan/three-body-lean/tree/269ff3774b10743b3805f4a9da3b94dc8a918754)
* [Inferring the mass list from seven local quantities](https://github.com/flyryan/three-body-lean/tree/77d471bbe9038ecb8adc485378c6adeda63d69da)
* [Recovering the full orbit from the size graph for arbitrary masses](https://github.com/flyryan/three-body-lean/tree/298273d8ac2d14a16bd4a11f2191ec6e7ecc104e)
* [Comparing rational launches and separating finite lists of motions](https://github.com/flyryan/three-body-lean/tree/11b75e66d5bdda470170f78cb83091560d504cc5)
* [One collision of unequal partners and the ambiguity of seven readings](https://github.com/flyryan/three-body-lean/tree/2b60a3fe1e80b5cc26ed644b56470425ce33bcb5)
* [The exact mass-ratio limit for eight readings](https://github.com/flyryan/three-body-lean/tree/29dace10f4d1b009164da8a5c3febd386e445353)
* [One collision at any angle with masses and energy given](https://github.com/flyryan/three-body-lean/tree/37509690d0e1ad689aa19f4e5ddcd5f257de3e9b)
* [The sharp orders at fixed masses and on the axis](https://github.com/flyryan/three-body-lean/tree/d2204991cc5591624448f3b296ad3b55841ed99b)
* [Counting the possible orbits at one collision](https://github.com/flyryan/three-body-lean/tree/8d85c10c97ec3488b8f3a16c693bedeb90cea266)
* [The six-coefficient angle test](https://github.com/flyryan/three-body-lean/tree/0ff820772395e26cea5c9eea4271d4508a66d0f3)
* [Collision data and two histories through order 19](https://github.com/flyryan/three-body-lean/tree/f9ca9f76bde29e5526d0bc82f38122778c6c5207)
* [Sharp orders for angular change and equal partners](https://github.com/flyryan/three-body-lean/tree/16e88729e81a8281334508b2fad731e02dd8a64f)
* [The finite comparison at any time and a test for collision data at every order](https://github.com/flyryan/three-body-lean/tree/e2306e712a11d2c62a51a4e584a0f034d057cd0f)
* [Two mass triples agreeing through order 23 and the measurement limit](https://github.com/flyryan/three-body-lean/tree/9cad107fe0596f85f1d869ae3f563ac0dfe7924e)
* [Opposite energy signs through order 25 and the general measurement limit](https://github.com/flyryan/three-body-lean/tree/a53e24e726a8c173f244f8141ed3210d0ccd15fe)
* [Optimal sampling and three alternatives at a collision](https://github.com/flyryan/three-body-lean/tree/5e9cc7fbf7f139feb160b43a38c3b206a1e9879d)
* [From a continuum to at most 120 orbits at one collision](https://github.com/flyryan/three-body-lean/tree/1e4c77b124abd9037e710a78563ca38c9f711820)
* [Five motions, three motions and a fixed-mass pair](https://github.com/flyryan/three-body-lean/tree/db8f3d9dbe13dd92a75d86fce56697e6af8ccd41)
* [The order-20 result with masses known](https://github.com/flyryan/three-body-lean/tree/381a9670fdf8026a4d98dec205525b8544ad01c2)
* [A test for infinitely many motions](https://github.com/flyryan/three-body-lean/tree/e1b9c836ff52e6b525809f31c5ad1e7d7bf58f51)
* [Nine measurements for a finite list](https://github.com/flyryan/three-body-lean/tree/5fbb7626edc557fbeae7d9943206987d1fc5557f)
* [Testing time symmetry](https://github.com/flyryan/three-body-lean/tree/9b7aaa3586e117478697e39345276c41a11e9622)
* [The mass calculator](https://github.com/flyryan/three-body-lean/tree/af1ea3f57a06eda5a48ed5b5043409787e039232)
* [Six readings for known masses](https://github.com/flyryan/three-body-lean/tree/96f275c39c89fcab960667141f8670201a7d1844)
* [The minimum test for time symmetry](https://github.com/flyryan/three-body-lean/tree/44ea5ecaaf7c6cab7019e560690b1bb7be02b517)
* [Near triple collapse and the limits of velocity programs](https://github.com/flyryan/three-body-lean/tree/28f407c0d0923876e30309431c07bd7f863ad84b)
* [At most three exceptions for any lighter pair](https://github.com/flyryan/three-body-lean/tree/7e865083371900574e8bdb0ed9fdb6f766081ef3)
* [The degree-29 threshold and the two-sign test](https://github.com/flyryan/three-body-lean/tree/6ae5f73da9940d99f606b4f19049d8762ddc6be8)
* [The measurement limit and a calculator for readings with error bars](https://github.com/flyryan/three-body-lean/tree/dcfa48c47b312d392a270af7b9ed0f1fd486e4ec)
* [How the lighter masses determine the number of exceptions](https://github.com/flyryan/three-body-lean/tree/1b20a6d1fb6957389f9b48180d6ce90b0ed6c668)
* [Every successful rounding precision](https://github.com/flyryan/three-body-lean/tree/80fa19d946f665d22408c461209c2dde6343bc71)
* [All positive masses and the limits of reading the split](https://github.com/flyryan/three-body-lean/tree/3902f2aedce2213f89218687250f028daf0e3ead)
* [The critical mass ratio and the interval that opens there](https://github.com/flyryan/three-body-lean/tree/322fb9bd85b992fb5efd748cc557930e79aabf4d)
* [Exact counts for three heavy masses and a million lighter units](https://github.com/flyryan/three-body-lean/tree/b28287d63c4fe89489a6db449d361681a5a3bdf0)
* [A verified search over the integer splits](https://github.com/flyryan/three-body-lean/tree/79c4511a4d0d9946789f8466ed92034b187c9df9)
* [The algebraic degrees of the two critical ratios and the obstruction to radicals](https://github.com/flyryan/three-body-lean/tree/09949cfc45baab73c40d85863a1af9a263f62d3d)
