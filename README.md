# Three bodies under gravity

[Proof index](docs/ProofIndex.md) · [Run Lean](docs/Verification.md) · [All findings](#all-findings) · [Open questions](#how-close-are-we-to-a-general-solution) · [Timeline](#timeline) · [References](docs/References.md)

Place three bodies of known masses at the corners of a triangle. Fix the velocity of their center of mass and choose a future time for them to meet. **Exactly one set of starting velocities brings all three to the same point at that time without an earlier lineup.**

Given the starting velocities, can we tell whether all three will ever meet? There’s an [exact test for an equilateral triangle at zero or positive energy](docs/StartingData.md). The project still lacks [a test that works for every starting configuration](#how-close-are-we-to-a-general-solution).

The [full list of findings](#all-findings) separates Lean proofs, conditional results, calculations and drafts. It includes [reconstructing motion from measurements](docs/Measurements.md) and [estimating the cost of finding seven close passes](docs/EncounterBudget.md).

## Main results verified in Lean

Lean is a program that checks each step of a mathematical proof against its definitions and assumptions. The links below open the formal statements. Whether the definitions capture the intended physics and whether the results are new are questions for [independent review](#questions-for-independent-review).

### 1. How many ways can a triangle collapse without lining up first?

**Lean checked** · [Proof and assumptions](docs/DirectCollapse.md) · [Newton’s equations and endpoints](ThreeBody/Incoming.lean#L22) · [Definition of a launch](ThreeBody/Incoming.lean#L33)

Fix the masses, starting triangle and motion of the center of mass. Energy throughout is measured relative to that center. A **direct collapse** means the bodies meet at one point without lining up earlier. They can spread apart before they fall together.

* Pick any positive time for the collision. **Exactly one set of starting velocities works.** Small changes in the triangle or the time change the answer continuously. [`physical_time`](ThreeBody/PhysicalLaunch.lean#L22) · [`physical_graph`](ThreeBody/PhysicalLaunch.lean#L89)
* Specify the energy instead. At zero or positive energy, **exactly one launch and collision time** fit. There is also exactly one launch and time for any prescribed nonnegative rate of shrinkage of the mass-weighted squared size. [`physical_energy`](ThreeBody/PhysicalLaunch.lean#L51) · [`physical_dilation`](ThreeBody/PhysicalLaunch.lean#L58)
* Just below zero, **at least two different launches** give the same energy and different collision times. Every triangle has such an interval of energies. Its width can depend on the triangle and masses. [`physical_negative`](ThreeBody/PhysicalLaunch.lean#L66)
* Give both energy and the rate of change of size. **At most one** direct launch fits, even when the bodies start by moving apart. Some combinations may give none. [`Collapse.measure_unique`](ThreeBody/LaunchReadings.lean#L52)

Once the masses and starting triangle are known, the [first two derivatives of the system’s squared size](docs/Measurements.md#two-derivatives-at-the-start-of-a-direct-collapse) tell us how fast that size is changing and how much energy the system has. [`Trace.direct_unique`](ThreeBody/MomentTrace.lean#L74)

These theorems use all three positions and velocities. Lean also checks the [change of coordinates in both directions](ThreeBody/RestoreFall.lean#L77). These results leave open what happens to other launches that pass through a lineup.

### 2. Will a given set of starting velocities lead to collapse?

**Lean checked** · [Starting data and examples](docs/StartingData.md) · [Assumptions at collisions](ThreeBody/TotalApproach.lean#L30)

For an **equilateral triangle at zero or positive energy**, there is an exact test. Look at how each body moves relative to the other two. All three sides must be shrinking at the same fractional rate, with no sideways motion. Those conditions are both necessary and sufficient, even when the masses are different. [`Sundman.equilateral_test`](ThreeBody/Equilateral.lean#L84)

For example, masses 1, 2 and 5 at the corners of a triangle with all sides of length one [meet at exactly one sixth of a time unit](docs/StartingData.md#a-collision-at-exactly-one-sixth-of-a-time-unit) with the specified velocities. An arbitrarily small change can prevent the collision even when the system is still shrinking and has zero angular momentum. [`UnitTriangle.exact_launch`](ThreeBody/UnitTriangle.lean#L97) · [`UnitTriangle.perturbed`](ThreeBody/UnitTriangle.lean#L72)

For **any starting triangle**, nonzero angular momentum rules out triple collision. At zero or positive energy Lean also gives a minimum inward speed and bounds on when a collision could happen. Those tests alone cannot confirm a collision for a general triangle. [`Sundman.exclude_spin`](ThreeBody/Sundman.lean#L94) · [`Sundman.Total.radial_bound`](ThreeBody/RadialBound.lean#L81) · [`Sundman.Total.latest`](ThreeBody/CollapseClock.lean#L67)

### 3. Can a single lineup tell us the whole history of a triangle?

**Lean checked** · [First alignment](docs/FirstAlignment.md) · [Existence proof](docs/Existence.md) · [Physical statement](ThreeBody/PhysicalAlignment.lean#L23)

Start three equal masses together and let them fly apart at zero total energy. If they form a triangle that changes shape, they eventually line up. **Every first lineup determines exactly one earlier sequence of shapes**, even when two bodies meet at the lineup. Each shape keeps the body labels and ignores position, rotation and scale. The description uses one orientation of the triangle. [`Uniform.planar`](ThreeBody/PhysicalAlignment.lean#L44) · [`Uniform.spatial`](ThreeBody/PhysicalAlignment.lean#L47)

Picture a disk with the equilateral triangle at its center and every lineup on its rim. Each route from the center follows a different history. Away from the center, each shape tells you which route you’re on and what fraction of the time has passed. This correspondence is continuous in both directions, including at the rim. [`Uniform.planar_disk`](ThreeBody/PhysicalAlignment.lean#L66) · [`Uniform.spatial_disk`](ThreeBody/PhysicalAlignment.lean#L70)

You can specify a lineup using just the three labeled distances. A zero distance identifies the pair that met. [`Uniform.planar_line`](ThreeBody/PhysicalLineup.lean#L73) · [`Uniform.spatial_line`](ThreeBody/PhysicalLineup.lean#L77) · [`Uniform.same_pairs`](ThreeBody/BinaryLineup.lean#L41)

This is the project’s formulation of [Hsiang and Straume’s Conjecture 50](https://arxiv.org/pdf/math-ph/0608060#page=71). The [first-alignment note](docs/FirstAlignment.md#review-boundary) explains how the disk corresponds to one hemisphere of the authors’ shape sphere.

### 4. When does a straight path minimize action?

**Lean checked** · [Euler proof](docs/Euler.md) · [What counts as a competing path](ThreeBody/Physical.lean#L36)

Three bodies start together and move apart along a line, keeping the same ratio between the gaps. Can another path reach the same positions with lower *action*? Moving fast and spending time close together both add to this cost. Competing paths may bend into space and take different amounts of time.

With equal outer masses, the straight path wins or ties exactly when **the middle mass is at least 13.75 times either outer mass**. Below that, a bent path costs less even in the same amount of time. [`Outer.sharp`](ThreeBody/Symmetric.lean#L82) · [`Euler.destabilize`](ThreeBody/Necessity.lean#L82)

The number 13.75 [already appears in the symmetric problem](docs/References.md#the-earlier-threshold-in-the-isosceles-problem). The proof here allows paths that break symmetry and gives a criterion for arbitrary positive masses at any nonnegative energy. [`Gaps.all_energies`](ThreeBody/Clock.lean#L153)

## How to check the proofs

With Git and [elan](https://github.com/leanprover/elan) installed, run

```sh
git clone https://github.com/flyryan/three-body-lean.git
cd three-body-lean
./verify.sh
```

The [verification script](verify.sh) builds the library and replays all **142 local proof modules** in Lean’s kernel. The [proof index](docs/ProofIndex.md) links the **254 named declarations** in the axiom audit to their source. These include intermediate steps in larger proofs.

The [reproduction instructions](docs/Verification.md) also include a [separate Python check](docs/data/check_readings.py) of the encounter data. It uses exact fractions and runs independently of Lean.

## All findings

The results below are grouped by research question. **Calculation** means a worked example or an arithmetic check. **Draft** means a mathematical argument still needs review. The linked guides cover the proofs and selected examples. The working drafts and full simulation software are separate.

<details>
<summary><strong>Direct collapse, including a triangle that changes shape</strong> · Lean proofs and separate calculations</summary>

* **Lean checked.** Newton’s three accelerations give the reduced force used in the proof. Every reduced direct solution can be converted back to a physical one. [`Masses.project_accel`](ThreeBody/PhysicalForces.lean#L72) · [`Flight.lift`](ThreeBody/RestoreFall.lean#L46)
* **Lean checked.** The velocity at launch is the right-hand derivative of position. The formula for the rate of shrinkage agrees with the derivative of the mass-weighted squared size. [`Fall.starting_velocity`](ThreeBody/LaunchReadings.lean#L22) · [`Fall.starting_dilation`](ThreeBody/LaunchReadings.lean#L31)
* **Lean checked.** A direct motion has zero angular momentum. Its energy is constant even though its speed need not stay bounded as it approaches collision. [`Flight.still`](ThreeBody/FlightInitial.lean#L120) · [`Flight.hr`](ThreeBody/Flight.lean#L63)
* **Lean checked.** For a fixed starting triangle, very short trips require large positive energy. There are arbitrarily long trips that begin by expanding, with negative energies as close to zero as desired. [`Schedule.large_for_short`](ThreeBody/DurationEstimates.lean#L62) · [`Schedule.small_negative`](ThreeBody/DurationEstimates.lean#L114)
* **Lean checked.** The comparison works for all direct solutions in the stated class, including those that initially expand. A velocity that works cannot give two different direct collision times. [`Flight.velocity_unique`](ThreeBody/FlightCompare.lean#L99) · [`DirectLaunch.time_injective`](ThreeBody/InverseLaunch.lean#L36)
* **Calculation · no Lean.** In a [changing triangle with masses 17, 26 and 41](docs/ResearchMap.md#2-can-we-work-backward-from-triple-collapse), the sides approach equal lengths relative to one another as all three shrink to zero.
* **Calculation · no Lean.** With the same masses, one fixed triangle and energy −35/8, two launches reach collapse at about 1.106 and 6.152. The longer trip starts by expanding. Separate calculations track both branches across intervals of negative energy.
* **Calculation · no Lean.** Exact velocity identities pick out examples that collapse. Bounds on rounded velocities can exclude collapse in some cases. The tests also identify regions of velocities that guarantee escape.

</details>

<details>
<summary><strong>What if the bodies line up before they collapse?</strong> · Lean tests and proposed counts</summary>

* **Lean checked.** Even with earlier lineups and [certain two-body collisions](docs/StartingData.md#which-motions-count), a triple collision requires zero angular momentum. The proof gives a necessary inequality involving the starting data and the collision time at any energy. [`Sundman.Total.zero_angular`](ThreeBody/Sundman.lean#L61) · [`Sundman.Total.deadline`](ThreeBody/Sundman.lean#L72)
* **Lean checked.** At zero or positive energy, a collision requires a minimum inward speed. The latest possible time depends only on the initial size, masses and gravity. An equilateral start at zero energy attains the bound. [`Sundman.EventuallyCollides.test`](ThreeBody/Equilateral.lean#L27) · [`Sundman.Total.earliest`](ThreeBody/CollapseClock.lean#L80) · [`Sundman.Total.latest`](ThreeBody/CollapseClock.lean#L67) · [`Sundman.Total.parabolic_clock`](ThreeBody/ParabolicClock.lean#L48)
* **Lean checked.** Fix the masses, an equilateral starting triangle and the velocity of its center of mass. For each nonnegative energy, exactly one set of starting velocities leads to triple collision. [`Sundman.equilateral_energy`](ThreeBody/Equilateral.lean#L94)
* **Calculation · partial Lean proof.** A [triangle with three unequal sides and three different masses](docs/StartingData.md#why-the-printed-digits-matter) has three reported launches at energy 1. Two have an earlier lineup. Lean proves that exactly one direct launch exists and that none of the three velocities printed to six decimal places gives an exact collision. The full count of three remains under review. [`Scalene.direct`](ThreeBody/Scalene.lean#L27) · [`Scalene.rounded`](ThreeBody/Scalene.lean#L49)
* **Draft.** At zero energy, the proposed count of collapse velocities is finite for every starting triangle, allowing previous lineups and isolated two-body collisions.
* **Draft.** At nonnegative energy, the proposed count is finite, odd and stable under small changes at regular starting triangles. At these triangles the solutions remain separated when the inputs change.
* **Draft.** Examples would realize every positive odd count, even for some unequal masses. Two solutions can merge in a symmetric family. The number of launches can grow without bound as a triangle flattens.
* **Draft.** For bodies starting on a line at nonnegative energy, finitely many collapse launches would stay on that line. Exactly one avoids earlier two-body collisions. In certain orderings infinitely many other launches leave the line before returning to collapse.
* **Draft.** For fixed size and nonnegative energy, a compact region of noncollinear shapes would contain only finitely many possible exceptions to finite counts. Near a line in an ordering with oscillating transverse motion, the count would grow logarithmically as the triangle flattens.
* **Draft.** On the other side of the [Euler action threshold](docs/Euler.md#precise-statement), including equality, the proposed launch count stays bounded near ordinary lineups away from two-body collisions. At zero energy the draft identifies precisely which orderings allow infinitely many launches on the line in a fixed plane.
* **Draft.** Under bounds on the normalized potential and energy, the proposed bound on earlier lineups grows logarithmically as the starting triangle flattens. A separate test uses changes in shape to rule out collapse.
* **Draft.** A proposed procedure represents all nonnegative-energy launches by polynomial equations on a finite collection of regions. It isolates individual solutions at regular triangles. A finite description alone does not give an exact count at every exceptional triangle.

[Why the direct proof stops at a lineup](docs/DirectCollapse.md#scope-of-the-formalization)

</details>

<details>
<summary><strong>First alignments, motion from rest and escape</strong> · Lean proofs for equal masses at zero energy, other cases in draft</summary>

* **Lean checked.** A changing triangle in the equal-mass ejection problem reaches a line in finite time. Histories cannot cross in the interior or arrive independently at the same binary endpoint. [`Motion.first_hit`](ThreeBody/First.lean#L104) · [`FirstHit.meet_inside`](ThreeBody/Arc.lean#L96) · [`FirstHit.meet_end`](ThreeBody/Arc.lean#L110)
* **Lean checked.** Every lineup occurs, and each interior shape other than the equilateral one fixes both the route and the time fraction. [`Shapes.unique_alignment`](ThreeBody/History.lean#L101) · [`Shapes.unique_interior`](ThreeBody/History.lean#L107)
* **Lean checked.** The disk coordinates preserve exactly the ratios of the three labeled side lengths. Changing the common mass or the strength of gravity changes the clock. The normalized histories stay the same. [`Uniform.shape_iff`](ThreeBody/MeasuredShape.lean#L49) · [`Uniform.observed_iff`](ThreeBody/RestoreEjection.lean#L73)
* **Lean checked.** All three choices of colliding pair occur as first lineups. The proof allows a zero distance at the endpoint. [`Uniform.planar_binary`](ThreeBody/BinaryLineup.lean#L55) · [`Uniform.spatial_binary`](ThreeBody/BinaryLineup.lean#L58)
* **Draft · no Lean.** For unequal masses, the proposed alternatives are that every first lineup is reachable or one closed interval is missing. In the second case one exceptional motion approaches a line forever.
* **Draft · no Lean.** For bodies [released from rest](docs/References.md#a-distinct-initial-condition) at fixed energy, the first lineup with its size retained would determine the starting triangle.
* **Draft · no Lean.** Other comparisons minimize action with the final orientation free. They include endpoints on a line and study how the minimum changes with the endpoint.
* **Draft · no Lean.** At zero angular momentum, the proposed description of motions that never line up uses the limiting shape at zero energy. At positive energy it uses the final velocities and, when two tie, an additional angle.

</details>

<details>
<summary><strong>Action along straight paths</strong> · Lean checked</summary>

* **Lean checked.** Every ordering of three positive masses admits a balanced straight configuration. The corresponding expanding motion satisfies Newton’s equations for the two gaps. [`Masses.exists_euler`](ThreeBody/Masses.lean#L76) · [`Masses.newton`](ThreeBody/Newton.lean#L118)
* **Lean checked.** The change to relative coordinates preserves the potential and separates the kinetic energy of the center of mass. [`Masses.potential`](ThreeBody/Masses.lean#L84) · [`Masses.inertia`](ThreeBody/Masses.lean#L94)
* **Lean checked.** The lower bound applies to paths of arbitrary duration. The straight path attains it on one side of the threshold, including equality. On the other side an explicit perturbation lowers the cost. [`Euler.lower_bound`](ThreeBody/Action.lean#L160) · [`Euler.axis_attains`](ThreeBody/Orbit.lean#L102) · [`Euler.minimizes_iff`](ThreeBody/Necessity.lean#L94)
* **Lean checked.** At any nonnegative energy the expanding path reaches every positive target radius. [`Clock.ray`](ThreeBody/Clock.lean#L131) · [`Clock.reaches`](ThreeBody/Clock.lean#L145)

</details>

<details>
<summary><strong>Predicting motion at collisions</strong> · Calculations and drafts, no Lean</summary>

* **Calculation.** Interval bounds enclose ordinary motion. Changes of coordinates and clock let the solver follow isolated two-body collisions in the plane and in space.
* **Calculation.** A [three-dimensional test](docs/ResearchMap.md#3-can-we-predict-through-a-collision) encloses positions before, at and after a collision at exactly 1/4096. The velocities of the colliding pair are singular at contact.
* **Calculation.** Collapse-time intervals contain the known answers 1/3 and π/4 in two tests. One test assumes an upper bound on the time. Other checks follow an unequal-mass triangle through a turnaround.
* **Draft.** One polynomial system with a different clock could cover all three pairs up to total collapse. Computing a precise physical time from that clock still needs error and cost bounds.
* **Draft.** Different ways of smoothing a collision or taking a limit of near misses can give different outgoing motions. A physical rule for continuing after total collapse remains open.

</details>

<details>
<summary><strong>Seven close passes and the cost of finding them</strong> · Lean checks the starting data, table and counting rule</summary>

* **Lean checked.** In the [seven-pass example with masses 3, 4 and 5](docs/Seven.md#the-experiment), multiplying all three starting velocities by the same nonzero number always leaves some angular momentum. That rules out triple collision. The same conclusion holds for a separate family in which each of [22 inputs changes independently](docs/Seven.md#independent-changes-to-the-inputs) by at most $2^{-16}$ from its original value. [`Seven.exclude`](ThreeBody/SevenVelocity.lean#L37) · [`Seven.Neighborhood.exclude`](ThreeBody/SevenNeighborhood.lean#L104)
* **Lean checked.** For all inputs covered by the [fourteen formulas](docs/Seven.md), the time intervals stay in order and the fifth pass is closest within the reported bounds. At the original input the formula intervals fit inside both run intervals. [`Seven.table`](ThreeBody/SevenTable.lean#L39) · [`Seven.nominal`](ThreeBody/SevenTable.lean#L56)
* **Lean checked, conditional.** The [counting rule](docs/Seven.md#what-would-prove-that-no-encounter-was-missed) gives exactly seven minima if the solver supplies a complete set of interval bounds. Lean still needs those bounds for the actual motion. [`Seven.Cover.seven`](ThreeBody/SevenCount.lean#L100)
* **Calculation · no Lean integration.** Two runs found the same [seven close passes](docs/ResearchMap.md#4-what-happens-after-repeated-close-encounters) in 12 time units. Their closest approach was about 0.00853. The runs bounded the separations between steps.
* **Calculation · no Lean integration.** A separate calculation varied all starting velocities by a common factor from −2 to 2. Fourteen polynomials approximate the times and distances of the seven passes. Preparing those formulas required solving the family first.
* **Lean checked, conditional.** The [work estimate](docs/EncounterBudget.md) uses 864 steps in a changed clock. At 40 bits of accuracy, the plan calls for 828,364,320 coefficient products and at most 1,194 state evaluations. Lean checks the formulas, the search and both stopping rules. The bounds for the actual trajectories remain to be verified. [`Seven.Plan.Scan.forty_bits`](ThreeBody/SevenOutput.lean#L64)
* **Lean and exact arithmetic.** A [second table](docs/Seven.md#reproducing-the-coefficient-checks) describes independent changes to all 22 inputs. The reported coefficient sums and error bounds imply a gap of more than 0.75 time units between successive passes, and the fifth pass is still the closest. The file contains 14 formulas. A separate Python check compares their coefficients to the Lean inputs. [`Seven.Cube.table`](ThreeBody/SevenCube.lean#L139)
* **Calculation · no Lean integration.** The [longer runs](docs/ResearchMap.md#4-what-happens-after-repeated-close-encounters) report 13 qualifying passes in 24 time units and 27 in 49. The closest distance in the ninth pass is below 0.000415.
* **Calculation · no Lean.** A different system with a distant third body allows a prediction of seven encounters from initial bounds. This guarantee applies to that family only.
* **Draft.** The proposed work estimates account for rejected steps, changes of coordinates and the precision needed through repeated encounters. Some guarantees from initial conditions alone are much too large to use.
* **Draft.** Systems with the same conserved quantities can have very different encounter counts. Bounding the minimum separation alone leaves open how often close passes occur.

</details>

<details>
<summary><strong>Reconstructing motion from changes in size</strong> · Lean proofs for direct collapse, broader questions in draft</summary>

Here “size” means [the moment of inertia](docs/ResearchMap.md#5-how-much-can-one-measurement-reveal). Each derivative measures how quickly the previous measurement is changing.

* **Lean checked.** For direct collapse, the [first two right derivatives](docs/Measurements.md) determine the initial rate of shrinkage and energy. With the masses, triangle and center motion fixed, at most one direct launch fits both readings. [`Trace.first`](ThreeBody/MomentTrace.lean#L25) · [`Trace.second`](ThreeBody/MomentTrace.lean#L31) · [`Trace.direct_unique`](ThreeBody/MomentTrace.lean#L74)
* **Lean checked.** The first derivative alone determines one direct launch if it is zero or negative. The second derivative alone determines one above a threshold, including equality. Just below the threshold at least two launches share the second derivative. [`Trace.by_slope`](ThreeBody/TraceLaunch.lean#L51) · [`Trace.by_curvature`](ThreeBody/TraceLaunch.lean#L56) · [`Trace.below_threshold`](ThreeBody/TraceLaunch.lean#L64)
* **Calculation.** Reproducing the known figure-eight orbit tested the numerical method. Exact determinant calculations then tested whether changes in size distinguish nearby states.
* **Draft.** With conserved quantities fixed, derivatives through order four in the plane or six in space would distinguish nearby states at regular points after removing symmetries.
* **Draft.** For motions that keep their shape, four measurements of size and its derivatives would identify the possible states at fixed energy and angular momentum, including circular motion. Separate work treats nearby symmetric states where a linear test fails.
* **Draft.** For bodies that stay on a line but change their spacing ratios, the proposed derivative bounds are seven while the shape is changing and twelve even at a turning point, given masses and energy.
* **Draft.** If the starting triangle, masses and energy are known and angular momentum is zero, order seven would generally recover the velocities. One unequal-mass test requires order six.
* **Draft.** At an isolated binary collision, a fractional power in the size record would identify the colliding pair up to equal masses. Higher terms can encode the incoming direction.
* **Draft.** Other work bounds how many derivatives suffice to compare exact size histories, covers possible states when masses are unknown, and studies the effects of noise and near symmetry.

</details>

<details>
<summary><strong>Recovering the initial state from close passes</strong> · Conditional Lean proof and exact arithmetic</summary>

* **Lean checked, conditional.** The seven encounters give 14 readings, one time and one distance per pass. If all 91 selections of twelve readings meet the required derivative bounds, the local reconstruction tolerates two missing readings or one unknown bad reading. This includes losing an entire encounter. [`Recovery.Certificate`](ThreeBody/ReadingInverse.lean#L30) · [`Recovery.AllSelections.two_missing`](ThreeBody/ReadingErrors.lean#L61) · [`Recovery.AllSelections.one_bad`](ThreeBody/ReadingErrors.lean#L67)
* **Exact arithmetic outside Lean.** A [reproducible calculation](docs/Measurements.md#checking-the-numerical-bounds) checks the bounds for all 91 selections using the recorded coefficients. The proposed application estimates the masses and relative starting state near one example. The physical derivative estimates are still under review.

</details>

<details>
<summary><strong>What can a computer decide from the starting data?</strong> · Lean test for exact inputs, other cases in draft</summary>

* **Lean checked.** For equilateral starts at nonnegative energy the [test](docs/StartingData.md#tests-on-the-initial-state) uses only the supplied positions and velocities. It requires exact equality. [`Sundman.equilateral_test`](ThreeBody/Equilateral.lean#L84)
* **Calculation · no Lean.** A separate test for exact fractional inputs returns collapse, no collapse or undecided.
* **Draft.** For inputs supplied one digit at a time, deciding exact collision can require knowing whether an infinite stream ever contains a 1. The draft treats the distinction between a binary encounter and a near miss, and a separate nonnegative-energy collapse question.
* **Draft.** At negative energy the proposed test for eventual collapse is as hard as deciding whether an infinite stream contains only finitely many 1s. The proposed lower bounds include unequal masses, fixed scalene triangles and motions without binary collisions.
* **Draft.** With an energy lower bound and a finite deadline the proposed number of exact yes-or-no tests grows in steps with the deadline. Promising collapse by the deadline saves one such test in the stated bound.
* **Draft.** Computing an entire path stopped at total collapse, its lifetime and one number measuring accumulated size may each require the same information. Computing both time directions can require more.

[What a stream of digits changes](docs/ResearchMap.md#6-which-questions-might-require-more-information). These claims about arbitrarily long input streams leave the problem for exact rational starting data open.

</details>

## How close are we to a general solution?

[Sundman gave a convergent series in 1912](docs/ResearchMap.md#what-already-existed) for nonzero angular momentum. A useful prediction also needs an error bound and an affordable amount of computation. The project still has three big gaps.

1. **Recognize collapse from the actual velocities.** The [equilateral test](docs/StartingData.md) settles one case. For a general triangle, a launch can pass the necessary tests and still leave us unsure whether the bodies will meet.
2. **Know how much computation will be enough.** Two calculations found the same seven close passes. A [conditional work bound](docs/EncounterBudget.md) describes what would guarantee the count for a range of nearby inputs. For arbitrary inputs, we still can’t say in advance how much work will find every pass to a chosen accuracy.
3. **Decide what happens after all three meet.** Newton’s point-mass equations become singular there. Continuing the motion would require an extra physical assumption.

[The research map](docs/ResearchMap.md) explains why these questions have different answers and gives the starting data for the seven-pass test.

## Why I'm sharing this

I'm Ryan ([`@flyryan`](https://github.com/flyryan)). My expertise is in AI. I'm not a mathematician, and the celestial mechanics in this project is well outside my depth.

I've been using the three-body problem as an informal benchmark. When a new model comes out, I give it the work so far, ask it to find mistakes, and see whether it can get any further. I keep coming back to the same problem because the next model has to deal with the claims the last one left behind.

My experience with AI has given me a pretty good sense of when a model is bluffing. It hasn't given me the expertise to referee a proof in celestial mechanics. That's why I asked for a version that other people could run through a proof checker.

The Euler criterion is the first result from that experiment that I felt was worth putting in front of the wider mathematical community. There was a specific question in the literature, a short argument I could point people to, and a way for someone else to inspect exactly what the computer checked. If there's a mistake in how we've translated the physics into mathematics, or a paper that already settles this, I'd like to know.

## Timeline

* **July 2026.** I designed the test in Codex with `gpt-5.6-sol`, then tried it in ChatGPT. I started with a known figure-eight orbit and asked how much of the motion I could reconstruct from changes in the system’s overall size.
* **September.** I extended the ChatGPT calculations to unknown masses. In Codex, `gpt-6-astra` checked the work and developed a way to follow two bodies through a collision in a plane.
* **November.** With `gpt-6.2-sol` I tested collisions in three dimensions. With `gpt-6.2-astra` I studied seven close passes and the collapse of three unequal masses whose triangle changes shape.
* **December.** I asked `gpt-6.3-astra` to revisit the problem, challenge the proofs and translate them into Lean. The Lean proofs cover direct collapse, tests on starting velocities, first alignments and straight paths. They also cover measurements of squared size and parts of the seven-pass calculation.

I chose the questions and asked for checks. The models developed the arguments and wrote the code. The [detailed timeline](docs/Timeline.md) lists the results by date and model.

## Questions for independent review

* **Celestial mechanics.** Do the [direct-collapse assumptions](docs/DirectCollapse.md#scope-of-the-formalization) and the [rules for earlier two-body collisions](docs/StartingData.md#which-motions-count) cover the intended Newtonian motions? Has the change in the number of launches near zero energy been proved elsewhere?
* **Shape geometry.** Does the [formal version of Conjecture 50](docs/FirstAlignment.md#review-boundary) match the original, especially at a binary collision?
* **Calculus of variations.** Does the [class of competing paths](docs/Euler.md#precise-statement) match the free-time question, and is there an earlier proof for arbitrary masses?

Please [open an issue](https://github.com/flyryan/three-body-lean/issues) with a reference, counterexample or correction. A specific mismatch between a theorem and the physics would be especially useful.
