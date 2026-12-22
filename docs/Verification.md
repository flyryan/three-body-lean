# How to check the project

[Project](../README.md) · [Proof index](ProofIndex.md) · [Direct collapse](DirectCollapse.md) · [First alignment](FirstAlignment.md) · [Euler argument](Euler.md) · [References](References.md)

## Choose a check

For the [three new papers](../papers/README.md#reproduce-the-results), follow the isolated build instructions for [turning planes](../papers/turning/README.md#replay-the-proof), [escape identities](../papers/escape/README.md#reproduce-the-proof) or [prescribed rates](../papers/prescribed/Verification.md). The root build also excludes the [experimental sources](../experiments/README.md).

[Limits of the proofs](#where-the-proofs-stop) · [Build from source](#run-from-source) · [Find a proof by topic](ProofIndex.md) · [Two escape calculations](#the-two-right-triangles) · [Seven close passes](#checking-the-seven-pass-calculation)

* For the [Lean proofs](ProofIndex.md), follow the steps below. The proof checker uses the definitions and hypotheses written in Lean.
* For the one-orbit theorems, [check the equations in the state variables](../albouy/problem3/ordinary/Verification.md#rebuild-and-replay) first. Keep the resulting build directory for [one observation with time](../albouy/problem3/time/README.md#reproduction) or [several dates](../albouy/problem3/dates/README.md#reproduction). The latter checks both extensions. These standalone checks are separate from the library audit below.
* For [three bodies that stay on a line](../albouy/problem3/line/Verification.md#rebuild-the-lean-proofs), the separate check adds 398 modules to the 1,840 used for the state equations. It replays all 2,238 modules. The axiom scan covers 2,019 mathematical modules. The other 219 print definitions, statements and axiom lists.

* For the [turning-plane theorem with distinct limiting velocities](../albouy/Wintner/README.md#check-the-proof), use its standalone package. Its 781 modules include 75 also used by the constant-inclination proof. Both builds are separate from the main library totals.
* If [two of four bodies have the same limiting velocity](../albouy/Wintner/paired/README.md#reproduction), use the companion check in the same folder. It compiles 407 modules, including 148 shared with the distinct-velocity proof. A second command checks that the symmetry axis or reflection normal is the limiting direction of the pair. The [existence proof](../albouy/Wintner/paired/arrival/README.md#reproduction) uses the initial build and adds 33 modules. It checks the mass criterion in both directions.
* For [prescribed limiting velocities](../albouy/Wintner/paired/triangles/README.md#reproduction), reuse those two builds. The next 32 modules give a total of 472 in the triangle check. The final command checks the separate determinant argument. Both run fresh transitive kernel replays.
* The [angular momentum and turning rate proof](../albouy/Wintner/paired/rotor/README.md#reproduction) uses those 472 modules, the determinant proof and 18 additional modules. Its own 491-module check includes a fresh replay.
* The [velocity diagram check](../albouy/Wintner/diagram/README.md#how-the-result-was-checked) rebuilds 957 prerequisites and 33 additional modules. Lean checks the six possible answers. The command-line parser and separate runs on 527 examples are outside that proof.
* The [collinear limit check](../albouy/Wintner/shear/README.md#how-the-result-was-checked) rebuilds 406 modules. A separate exact calculation checks some coefficients and signs. The proof uses no numerical trajectory data.
* The [equal-spacing check](../albouy/Wintner/steps/README.md#how-the-result-was-checked) rebuilds 1,132 modules and checks the polynomial identities in Lean. Separate calculations regenerate seven input tables and test 1,103 calculator inputs.
* The [uneven-spacing check](../albouy/Wintner/uneven/README.md#what-is-checked) rebuilds 1,226 modules for the paper and 9 additional modules for the calculator. Independent arithmetic reproduces 17 coefficient lists. A separate run checks 2,066 calculator inputs.
* The [mass restriction proof](../albouy/Wintner/uneven/masses/README.md#check-the-proof) adds 33 modules to the same 1,226. The combined replay includes the physical theorem, the two counting bounds and the existence of one direction of increase. It gives no numerical polynomial or step bound.
* The [spacing and counting proof](../albouy/Wintner/uneven/masses/spacing/README.md#check-the-proof) builds 26 more modules and replays the resulting 1,285. The independent AI-assisted check repeated the kernel replay and tested the force comparisons. The bounds leave the existence of turns at asymmetric central limits open.
* The [four-mass check](../albouy/Wintner/uneven/masses/spacing/box/README.md#check-the-proof) adds 55 modules and replays all 1,340. It excludes turns for the mass ratios 1, 2, 3, 4 and nearby values. A separate AI-assisted check rebuilt the additions, replayed the proof, reproduced the thirteen numerical files and tested twelve deliberately altered inputs. Lean checks the inequalities without assuming the numerical proposals are correct.
* The [turning-motion proof](../albouy/Wintner/uneven/masses/spacing/profiles/README.md#check-the-proof) extends the spacing proof by 191 modules and replays all 1,476. An independent AI-assisted review rebuilt and replayed the proof, recomputed the force expansion and tested the changes of scale and the polynomial eliminations. The bound at zero shear counts shapes of two data columns. It does not bound the number of motions.
* The [finite list proof](../albouy/Wintner/uneven/masses/spacing/profiles/finite/README.md#check-the-proof) adds 170 modules and replays all 1,646. An independent AI-assisted check rebuilt and replayed the proof, recomputed the coefficient matrix, and tested signs, changes of scale and label orders. For four distinct collinear limiting velocities and unpaired masses, the bound of 672 counts late motions. The [optional rank calculation](../albouy/Wintner/uneven/masses/spacing/profiles/finite/rank.py) supplies no input to Lean.
* The [proof for varying gaps](../albouy/Wintner/uneven/masses/spacing/profiles/finite/sites/README.md#check-the-proof) adds 165 modules and replays all 1,811. An independent AI-assisted check rebuilt and replayed the proof, recomputed both volume identities from particle forces and checked the gap threshold. The [arithmetic script](../albouy/Wintner/uneven/masses/spacing/profiles/finite/sites/volumes.py) is optional. The exceptional polynomial is proved to exist. Its coefficients are unknown.
* For the [three papers on preserved algebraic conditions](../albouy/problem3/README.md), follow the [standalone build and review guide](../albouy/problem3/Verification.md). The 848 mathematical modules in the full package are separate from the main library totals. The two smaller packages overlap with it.
* For the [constant-inclination theorem](../albouy/Inclination/README.md#check-the-proof), use the standalone package. Its 78 proof modules and their axiom reports are separate from the main library totals.
* For a short executable example, [try the escape search](Detector.md#try-two-starting-triangles). The [launch proof](../ThreeBody/SpatialKeplerExample.lean#L49) and [long-term velocity and energy estimates](PairEnergy.md) are part of the library.
* For a case where the remaining pair collides infinitely often, [try the launch on a line](Ejection.md#reproduction). Both the [executable verdict](../ThreeBody/SpaceFlyoutSeparation.lean#L34) and [the physical result](../ThreeBody/SpaceFlyoutHitReports.lean#L65) are in the library.
* To vary the energy, [run three launches](Bounded.md#reproduction). To check the exact case where both energy margins vanish, [replay the sharper test](Work.md#reproduction).
* For [the general escape criterion](Detection.md), [replay one module](Detection.md#reproduction). To check [the observation times](Detection.md#check-the-observation-times) on both triangles, keep the outputs of the next two builds. [Add `--orbits`](Kepler.md#reproduction) to check the unique limiting two-body motion for each launch.
* For a complete calculation from rest to permanent escape, [start with 36–77–85](RightTriangle.md#reproduction). Lean checks all 410 steps, applies two different tests at time 67 and proves that all three distances stay positive for all time.
* For the [full numerical proof of Burrau’s triangle](Kernel.md#reproduction), use the separate build and replay commands. The basic library build checks the reusable lemmas. The large run generates the 82 additional proof blocks and applies them to the exact initial data.
* To see the proof checker do [the numeric work as well](KernelRuns.md), start with the two short examples. Their inputs are fractions in the Lean source. Each theorem can be checked without a generated file.
* For [the numerical and symbolic checks](../checks/README.md), use Python in a separate environment. The [lineup](../checks/README.md#checking-prescribed-lineups) and [flyby](../checks/README.md#checking-the-almost-symmetric-flyby) calculations also need C++17 and GMP. Each check lists the part of a draft it tests. These scripts run independently of Lean.
* The [seven-pass coefficient check](#checking-the-seven-pass-calculation) uses only the Python standard library. The [full speed calculation](../checks/README.md#checking-the-full-speed-range) tests the trajectories against Newton’s equations using a Lean program and a generated integer file.

## Where the proofs stop

The [proof index](ProofIndex.md) lists the exact statements. A Lean proof establishes its conclusion from its stated hypotheses. A proof about an approximation or a theorem with numerical assumptions can leave a substantial part of the physical problem open.

| What Lean checks | What still needs checking |
| --- | --- |
| **Euler motions** · [Which straight motions minimize action](Euler.md) for the stated paths, masses and energies | How the formal statement compares with earlier results and path conventions |
| **Conjecture 50** · [Existence, uniqueness and continuity through the first alignment](FirstAlignment.md), including binary endpoints, in the equal-mass formulation | [Agreement with the authors’ formulation](FirstAlignment.md#review-boundary) and the scope of extensions to unequal masses |
| **Triple collapse** · [Direct launches](DirectCollapse.md) for specified time or energy, plus [tests on starting velocities](StartingData.md) | A general decision for exact rational inputs. Some proposed counts with earlier alignments still rely on [unverified exclusions](drafts/first_lobe.md) |
| **Near symmetry and first alignments** · [Unbounded flybys](AlmostSymmetric.md) and [unequal-mass counterexamples](FirstMiddle.md) | The flybys leave the bounded-motion version open. Compare each question’s hypotheses to the formal statement |
| **Escape** · [Burrau’s exact release](Kernel.md), changes up to $`2^{-1200}`$ per component and the [36–77–85 triangle](RightTriangle.md) | The [wider Burrau calculation](Early.md) at $`2^{-55}`$ uses an external enclosure. Its conclusion in Lean depends on that enclosure |
| **Close encounters** · [Seven passes for the benchmark](Encounters.md) and [nearby starts](Transport.md) in the stated range | The [864-step budget](EncounterBudget.md#what-remains-outside-lean) for changes up to $`2^{-16}`$ in all 22 inputs still needs trajectory bounds. The [longer runs](LongRun.md) are numerical |
| **Recovery from seven passes** · [All 91 selections](ReadingTable.md) for the stored quadratic map, with a transfer theorem for other maps | The physical map needs [derivative estimates](ReadingTable.md#what-the-physical-problem-still-needs) throughout the input box |
| **Recovery from a size record** · [The sharp order at a binary collision](Twenty.md), [the first threshold](CriticalAlgebra.md) and [a finite comparison from an ordinary start](FiniteRecord.md) | The [explicit ordinary-start upper bound](FiniteRecord.md#an-explicit-upper-bound-outside-lean) is a written argument. Exact coefficients and noisy measurements are different inputs |

The [research map](ResearchMap.md) distinguishes the remaining scientific questions from the missing proof steps. The [drafts](drafts/README.md) also cover broader claims about periodic orbits, probabilities, earlier alignments and possible continuations after triple collapse. Their presence in the repository does not certify them. Axiom checks cannot establish historical priority or substitute for a specialist checking that a definition captures the intended physics.

## Run from source

The project pins [Lean 4.36.0](https://github.com/leanprover/lean4/releases/tag/v4.36.0) and [mathlib v4.36.0](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). The [Lake manifest](../lake-manifest.json) records exact dependency commits.

Install [elan](https://github.com/leanprover/elan) and Git, then run these commands in a Bash shell. A fresh run needs network access and several gigabytes of free space for Lean, mathlib and compiled artifacts.

```sh
git clone https://github.com/flyryan/three-body-lean.git
cd three-body-lean
./verify.sh
```

The [script](../verify.sh) fetches mathlib's compiled dependencies for the imported modules, builds the project, runs [Audit.lean](../Audit.lean), checks the list of axioms and replays each proof module. After the dependencies are available locally, `./verify.sh --offline` skips the cache download.

To inspect the build and the axiom reports separately after the first run, use

```sh
lake build ThreeBody
lake env lean Audit.lean
```

To replay a single module using Lean's kernel, run

```sh
lake env leanchecker --verbose ThreeBody.Necessity
```

Replay runs once per proof module. On the original macOS machine, Lean 4.36.0's `leanchecker` crashed while replaying multiple modules in a single invocation. Running each module in a fresh process avoids that failure. The root [ThreeBody.lean](../ThreeBody.lean) is an import list.

## What these checks mean

The library audit covers `ThreeBody/`. The following builds check 41 additional named results and the generated arithmetic.

| Build | Named results | What it checks |
| --- | ---: | --- |
| [Burrau](Kernel.md#reproduction) | [11](../BurrauKernel.lean#L97) | The 82 blocks and the permanent escape proof |
| [Burrau timing](Kernel.md#the-escape-speed-and-two-unit-windows) | [2](../BurrauTiming.lean) | Escape speed and windows of time on the limiting orbit |
| [36–77–85](RightTriangle.md#reproduction) | [4](../RightTriangle.lean) | Nine blocks and the second permanent escape proof |
| [Observations](../Observations.lean) | 4 | The six comparisons on both triangles |
| [Orbits](Kepler.md#reproduction) | [12](../Orbits.lean) | Convergence to periodic motion, [repeated speed intervals](Speeds.md) and [changes of direction](Reversals.md) for both exact releases and both spatial boxes |
| [Size readings](EnergyRecord.md#check-in-lean) | [8](../Readings.lean) | [Energy and periodic separation](EnergyRecord.md), then [the masses and actual separation](Weigh.md), for both exact releases and both spatial boxes |

The [two long-range forecasts](../forecasts/README.md) have a separate audit beyond those 41 results. They reuse both generated trajectories and check a tighter endpoint for the 3–4–5 flight. The [replay](../forecasts/README.md#reproduction) covers 66 additional proof modules. The [optional simulations](../forecasts/Checks.md#optional-trajectory-tests) play no role in the proofs.

Lean checks the source. The separate replay step uses Lean's own kernel to recheck the declarations of each local proof module against its imports. The imported toolchain and libraries are trusted. The standard mathematical axioms reported by this project are propositional extensionality (`propext`), classical choice (`Classical.choice`) and the soundness of quotient types (`Quot.sound`). Some statements use fewer. For example, `Crossings.normal_reached` needs none of the three, and `Seven.Cube.separation` uses only `propext`. The script checks the full axiom report for each named declaration. It also compares three lists, the public lemmas and theorems in `ThreeBody/`, the entries in `Audit.lean` and the [complete index](ProofIndex.md#complete-axiom-audit). A missing or duplicate entry fails the run.

The source check follows the file conventions here. Write `lemma` or `theorem` and its name on one line, with any `@[simp]` on that line or above it. Close named namespaces explicitly. The [supporting proofs](AuditCoverage.md) include small steps that are useful for tracing the arguments. Private helpers and definitions have no separate entry. Lean checks them when building the library and replaying the modules.

Axiom checks cannot tell whether the statement being proved is the one a mathematician intended. Read the definitions and the theorem together. In particular, inspect what is quantified universally and which conditions are supplied as hypotheses.

## Inspecting the partial proofs

The [collapse diagram](ProofIndex.md#8-the-change-from-three-launches-to-one) has three main inputs. Read [the physical correspondence](../ThreeBody/LaunchCount.lean#L31), [analytic bounds](../ThreeBody/HeightWindow.lean) and [sample assumptions](../ThreeBody/ThreeReadings.lean) before the conclusion. The [periodic motion proof](ProofIndex.md#9-repeated-crossings-and-joining-passages) separates the unconditional statement about words from the conditional existence of matched passages.

For the [observation experiment](Uncertainty.md#a-worked-example), read [the error assumptions](../ThreeBody/ProbeEvents.lean#L80) before [the probability bound](../ThreeBody/ProbeProbability.lean#L23). The count of nine in the arithmetic model and [the rounding threshold](../ThreeBody/ProbeProbability.lean#L89) can be checked independently of the Newtonian estimates.

## Checking the spatial solution

Start with [`Physical`](../ThreeBody/SpatialFlight.lean#L26), [`Flight`](../ThreeBody/SpatialFlight.lean#L40) and [`MaximalFlight`](../ThreeBody/Spatial.lean#L18). They refer only to masses, positions, physical times and ordinary derivatives. In particular, velocities of the colliding bodies have no prescribed value at contact.

Read the proof in both directions. [`Run.flight`](../ThreeBody/SpatialInertial.lean#L72) turns the constructed solution into a physical flight. [`Flight.follows`](../ThreeBody/SpatialExtension.lean#L25) represents every flight obeying those conditions. Together they give [existence and uniqueness on the longest interval](../ThreeBody/Spatial.lean#L35). The [proof guide](Spatial.md) explains the clock estimate and the role of each condition at a collision.

The [three possible starts at contact](../ThreeBody/SpatialBinaryStart.lean#L27) and [gap limits](../ThreeBody/SpatialContactLaw.lean#L16) have their own statements. The [numerical solver](../checks/README.md#predicting-positions) is a separate implementation. These proofs give no running-time guarantee for it.

## Checking the series and its position error

Start with the [formal statement](../ThreeBody/SpatialFormula.lean#L20). Its first field requires the same physical flight as the [spatial theorem](Spatial.md). Inspect the [initial state](../ThreeBody/SpatialPrepare.lean#L47), [coefficient rule](../ThreeBody/SpaceSeriesTerm.lean#L43) and [uniform complex extension](../ThreeBody/SpaceExplicit.lean#L16).

The [finite certificate](../ThreeBody/SpaceCertificate.lean#L50) involves rational endpoints and a finite sum of real coefficients. Check [why a pass guarantees accuracy](../ThreeBody/SpatialForecast.lean#L24), [why one exists for every attainable target](../ThreeBody/SpatialForecast.lean#L62) and [when that includes all real times](../ThreeBody/SpatialForecast.lean#L78).

The [three exact examples](../ThreeBody/SpatialCaseProof.lean#L42) prove contact and the change of center. The [separate Python checks](../checks/README.md#finding-positions-from-one-series) test arithmetic and the choice of brackets. The [guide](Series.md) explains which conclusions use the numerical runs.

## Checking the coefficient generator

Check the [meaning of the stored inputs](../ThreeBody/SpaceArithData.lean#L37) and the [statement about the resulting rows](../ThreeBody/SpaceArithTable.lean#L58). In [the version for fractions](../ThreeBody/SpaceArithRat.lean#L34) each entry is exactly equal to the corresponding real coefficient. The [independent calculation](../checks/README.md#computing-coefficients-in-lean) covers four starting states.

## Checking the rational search

Read the [input error contract](../ThreeBody/SpaceSearch.lean#L29) and the [inequalities checked by the program](../ThreeBody/SpaceSearch.lean#L61). For a single successful answer, inspect the [assumptions on its finite data](../ThreeBody/SpaceSearchPacket.lean#L34) and the [proof for physical positions](../ThreeBody/SpatialPacket.lean#L29). For termination, inspect [the search at increasing precision](../ThreeBody/SpaceSearchStage.lean#L97) and [the equivalence with membership in the time interval](../ThreeBody/SpatialPacket.lean#L68).

[Run the tests](../checks/README.md#checking-a-rational-forecast) to check the program against numerical data. The [test harness](../RunSeries.lean) and [table generator](../checks/series/packets.py) sit outside the proof library. The [guide](Search.md) gives the expected results and the accuracy assumptions.

## Checking a forecast from the transformed inputs

Read [the input relation](../ThreeBody/SpatialDirectProgram.lean#L38), [the program](../ThreeBody/SpatialDirectProgram.lean#L28) and [the guarantee on returned positions](../ThreeBody/SpatialDirectCertificate.lean#L33). The [coefficient proof](../ThreeBody/SpatialCompute.lean#L42) quantifies over any finite order. The [numerical tests](../checks/README.md#searching-from-transformed-inputs) exercise the program on four inputs, including three transformed rows centered on a collision.

## Checking forecasts from physical data

Read [the input test](../ThreeBody/SpatialRationalData.lean), [the exact angular momentum criterion](../ThreeBody/SpatialSpinCriterion.lean#L46) and [the physical theorem](../ThreeBody/SpatialInputProgram.lean#L59). The [general version](../ThreeBody/SpatialFullReturn.lean#L18) permits inputs described by approximations. The [command-line example](../checks/README.md#forecasting-from-positions-and-velocities) runs the rational version in both modes and checks it with independent Newtonian bounds.

The [impact examples](Impact.md) combine exact [starting data](../ThreeBody/SpaceReadOffset.lean#L60), [time translation](../ThreeBody/SpaceReadOrdinary.lean#L76) and a [fresh forecast](../ThreeBody/SpaceReadOffset.lean#L70). To check the printed input values, run the [separate Hamiltonian calculation](../checks/README.md#reconstructing-a-collision).

The [longer steps through contact](Passage.md) use a [polynomial test](../ThreeBody/SpaceLocalStep.lean#L55). Inspect the [bound throughout each step](../ThreeBody/SpaceLocalStep.lean#L69), [time bracket](../ThreeBody/SpaceLocalClock.lean#L83) and [separation test](../ThreeBody/SpaceLocalClear.lean#L53). The [crossing theorem](../ThreeBody/SpaceLocalCrossing.lean#L62) requires successful queries. The [independent calculation](../checks/README.md#following-the-bodies-after-contact) tests the actual output.

The [negative-energy theorem](RadialTime.md) gives a lower time bound for all ordinary starts and classifies equality. Inspect the [physical statement](../ThreeBody/SpatialRadialInterval.lean#L74), [necessary conditions](../ThreeBody/SpatialRadialCentral.lean#L61) and [explicit motion](../ThreeBody/SpatialRadialEnd.lean#L50). The [independent script](../checks/series/radial_time.py) computes accelerations from the individual pair forces and checks a family of radial fall times.

For [zero or positive energy](PositiveTime.md), start with the [two-sided bound](../ThreeBody/RadialSeriesDates.lean#L44). The [lower equality test](../ThreeBody/RadialSeriesFastest.lean#L28) concerns all the ordinary instants, including the start. The [upper equality test](../ThreeBody/RadialSeriesExtremes.lean#L39) only needs the initial shape. Both assume that the motion ends in a total collision. The [independent numerical checks](../checks/README.md#checking-the-collapse-time-bounds) evaluate the times for symmetric line examples.

The [rational endpoint decision](../ThreeBody/SpatialRadialVerdict.lean#L42) compares signs of sums of radicals. [Two collinear starts](../ThreeBody/SpatialEndpointTwins.lean#L39) and [a displaced triangle](../ThreeBody/SpatialEndpointTilt.lean#L29) are direct kernel checks. The [separate program](../checks/series/endpoint.py) tests the printed results using relative accelerations.

The [time test](Safety.md) checks a lower bound on the moment of inertia. Inspect the [threshold](../ThreeBody/SpatialQuadraticTest.lean#L72), its [exact implementation](../ThreeBody/SpatialExactWindow.lean#L60) and the [separate test cases](../checks/README.md#checking-a-time-before-running-the-forecast). In the equality cases it must leave the question open. A positive result certifies [the whole interval in the chosen direction](../ThreeBody/SpatialExactWindow.lean#L79).

The [earliest-date test](Endpoint.md) distinguishes a triple collision at the bound from survival through it. Check [what the decision means](../ThreeBody/SpatialEndpointDecision.lean), [when it guarantees an answer to a position query](../ThreeBody/SpatialEndpointQuery.lean) and [examples with the same date](../ThreeBody/SpatialEndpointExamples.lean). The [773 comparisons](../checks/README.md#testing-the-earliest-date) test the executable.

For [the complete future test](Future.md), compare the [single deadline](../ThreeBody/SpatialPositiveTest.lean#L63) with [the program’s success condition](../ThreeBody/SpatialPositiveDecision.lean#L31). The latter quantifies over all finite search limits. A negative answer at one limit has no such meaning. [Two line examples](../ThreeBody/SpatialPositiveExamples.lean#L37) exercise the tests directly in Lean’s kernel. [Independent arithmetic](../checks/README.md#testing-the-whole-future) checks four choices of precision on 495 inputs.

## Checking error after a sequence of steps

[Start with the rounding conditions](../ThreeBody/SpatialChain.lean#L32). Each step approximates a finite sum evaluated from the stored state. Check the [center correction](../ThreeBody/SpaceTightNorm.lean#L58), the [one-step bound](../ThreeBody/SpaceTightLocal.lean#L16) and the [induction](../ThreeBody/SpaceTightChain.lean#L16). The [comparison](../ThreeBody/SpaceTightCost.lean#L51) fixes an instant in the auxiliary clock. The [physical test](../ThreeBody/SpatialAdaptive.lean#L73) separately handles the requested time.

The [numerical checks](../checks/README.md#moving-the-center) include two coefficient calculations and deliberately spoiled roundings. The Lean theorem quantifies over every calculation that meets the stated error bounds. Checking that a specific program meets them requires separate work.

## Checking the bound on the second clock

Start with [the definition of the target](../ThreeBody/SpatialHours.lean#L54) and [the theorem](../ThreeBody/SpatialHours.lean#L59). In the [size estimate](../ThreeBody/SpatialHorizonFloor.lean#L43), the angular momentum component must be nonzero. In the [local cubic bound](../ThreeBody/SpaceMeterCubic.lean#L52), only the positive lower bound at that instant is required. The [numerical evaluation](../checks/README.md#bounding-the-second-clock) uses the same units and axes as the seven-pass test.

## Checking the position budget

Read [the guarantee](../ThreeBody/SpatialFiniteAnswer.lean#L61) together with [the meaning of a successful answer](../ThreeBody/SpatialFiniteAnswer.lean#L43). [The work bound](../ThreeBody/SpatialTotalTerms.lean#L49) counts the coefficients for both ends of every candidate interval. The [test on one example](../checks/README.md#evaluating-the-position-budget) evaluates the formulas separately from Lean.

## Checking the shared position table

The [window theorem](../ThreeBody/SpaceSharedFast.lean#L62) quantifies over drivers that satisfy the stated error conditions. The [rational construction](../ThreeBody/SpaceSharedAll.lean#L50) supplies such a driver. Follow the [uncertain comparison](../ThreeBody/SpaceSharedSign.lean#L25) through the [two levels of bisection](../ThreeBody/SpaceSharedFour.lean#L25) to the [final error test](../ThreeBody/SpaceSharedWindow.lean#L29). In the [operation count](../ThreeBody/SpaceArithCircuitPrice.lean#L60), check the hypothesis on the instruction counts and the distinction between a precision attempt and an accepted result. The [reproduction guide](../checks/README.md#reusing-the-series) gives the numerical comparison.

To check [the program that prints short fractions](../RunWindow.lean), start at [the final error bound](../ThreeBody/SpatialWindowShort.lean#L32). The program uses `buildStore` and `readShort` with the same plan and initial data. The [separate tests](../checks/README.md#many-times-in-one-run) use the original positions, velocities and accelerations, without the series recurrence.

## Inspecting the shape result

Start with [the physical statement](../ThreeBody/PhysicalAlignment.lean#L23) and [the transformation of histories](../ThreeBody/RestoreEjection.lean#L73). Then read [`Shapes.Conjecture50`](../ThreeBody/Conjecture50.lean) and the actual definitions of [`History`](../ThreeBody/History.lean) and [`Motion`](../ThreeBody/Ejection.lean). The proof guides explain [uniqueness and finite alignment](FirstAlignment.md) and [existence](Existence.md). Then inspect these groups of modules.

| Subject | Sources |
| --- | --- |
| Physical equations, choice of units and release from collision | [EqualFrame](../ThreeBody/EqualFrame.lean), [EqualUnits](../ThreeBody/EqualUnits.lean), [Eject](../ThreeBody/Eject.lean) |
| Distance ratios and the two directions of the coordinate change | [MeasuredShape](../ThreeBody/MeasuredShape.lean), [ProjectEjection](../ThreeBody/ProjectEjection.lean), [RestoreEjection](../ThreeBody/RestoreEjection.lean) |
| Center of mass, extension and physical conclusions | [MovingCenter](../ThreeBody/MovingCenter.lean), [PhysicalFirst](../ThreeBody/PhysicalFirst.lean), [PhysicalAlignment](../ThreeBody/PhysicalAlignment.lean) |
| Prescribed lineups and coincidence of a specific pair | [PhysicalLineup](../ThreeBody/PhysicalLineup.lean), [BinaryLineup](../ThreeBody/BinaryLineup.lean) |
| Force, virial and angular momentum | [Quadratic](../ThreeBody/Quadratic.lean), [Ejection](../ThreeBody/Ejection.lean), [Spin](../ThreeBody/Spin.lean), [Endpoints](../ThreeBody/Endpoints.lean) |
| Symmetric velocity matrix and bounds | [Frame](../ThreeBody/Frame.lean), [Riccati](../ThreeBody/Riccati.lean) |
| Comparing two motions through their endpoints | [Comparison](../ThreeBody/Comparison.lean), [Rigidity](../ThreeBody/Rigidity.lean), [Similarity](../ThreeBody/Similarity.lean) |
| Equality of shapes and ordinary uniqueness | [Field](../ThreeBody/Field.lean), [Crossing](../ThreeBody/Crossing.lean), [Shapes](../ThreeBody/Shapes.lean), [Arc](../ThreeBody/Arc.lean) |
| Equal-mass estimates and the equilateral limit | [EqualBounds](../ThreeBody/EqualBounds.lean), [EqualGeometry](../ThreeBody/EqualGeometry.lean), [Area](../ThreeBody/Area.lean), [Growth](../ThreeBody/Growth.lean), [Pole](../ThreeBody/Pole.lean) |
| First contact in finite time | [Horizon](../ThreeBody/Horizon.lean), [FiniteEnd](../ThreeBody/FiniteEnd.lean), [Energy](../ThreeBody/Energy.lean), [Join](../ThreeBody/Join.lean), [Continuation](../ThreeBody/Continuation.lean), [First](../ThreeBody/First.lean) |
| Minimization at positive smoothing | [Kinetic](../ThreeBody/Kinetic.lean), [CompactCurves](../ThreeBody/CompactCurves.lean), [Mix](../ThreeBody/Mix.lean), [SoftCost](../ThreeBody/SoftCost.lean), [Direct](../ThreeBody/Direct.lean), [Parameter](../ThreeBody/Parameter.lean), [Variation](../ThreeBody/Variation.lean), [Mirror](../ThreeBody/Mirror.lean), [SoftArc](../ThreeBody/SoftArc.lean) |
| Uniform bounds and interior regularity | [Fan](../ThreeBody/Fan.lean), [Spread](../ThreeBody/Spread.lean), [Impact](../ThreeBody/Impact.lean), [VelocityLimit](../ThreeBody/VelocityLimit.lean), [NewtonLimit](../ThreeBody/NewtonLimit.lean) |
| Taking a limit and restoring physical time | [Duration](../ThreeBody/Duration.lean), [CurveLimit](../ThreeBody/CurveLimit.lean), [TrackBounds](../ThreeBody/TrackBounds.lean), [ArcLimit](../ThreeBody/ArcLimit.lean), [PhysicalArc](../ThreeBody/PhysicalArc.lean) |
| Prescribed boundary point and normalized curves | [Boundary](../ThreeBody/Boundary.lean), [Disk](../ThreeBody/Disk.lean), [History](../ThreeBody/History.lean), [Conjecture50](../ThreeBody/Conjecture50.lean) |
| Continuous variation of the entire family | [MovingTime](../ThreeBody/MovingTime.lean), [EndpointAngles](../ThreeBody/EndpointAngles.lean), [PolarDisk](../ThreeBody/PolarDisk.lean), [DiskHomeo](../ThreeBody/DiskHomeo.lean) |

## Inspecting the order of the side lengths

Start with the [release conditions](../ThreeBody/NewtonDrop.lean#L49) and [quantifiers](../ThreeBody/OrderingIff.lean#L23). The [positive direction](../ThreeBody/OrderingIff.lean#L56) works on any noncollinear segment from rest. The converse uses [a single interval for nearby triangles](../ThreeBody/LocalFlow.lean#L17) and an [explicit perturbation](../ThreeBody/ShiftApex.lean#L41) of an isosceles triangle. For fixed masses 1, 2 and 3, [the full time bracket](../ThreeBody/BoxCrossing.lean#L44) is checked in Lean. A [separate numerical run](SideOrdering.md#a-specific-release) helps reproduce the example.

For the [middle-body result](FirstMiddle.md), check the [closed interval and endpoint definition](../ThreeBody/FirstLine.lean#L19), [the open families of releases](../ThreeBody/Nudge.lean#L51) and [the continuation proof](../ThreeBody/Arrival.lean#L17). The proof treats [order on earlier segments](../ThreeBody/OrderingIff.lean#L79), [preservation through a first lineup](../ThreeBody/LongestSide.lean#L83) and [the weaker prediction of the middle body alone](../ThreeBody/LongestSide.lean#L61) separately.

## Inspecting the first lineup map

Check which information the [map](../ThreeBody/BrakeMap.lean#L43) keeps. The [existence proof](../ThreeBody/FirstContact.lean#L26) starts from an arbitrary noncollinear triangle. The [comparison of two falls](BrakeMap.md#how-the-proof-works) uses only continuous positions at the last instant. The [physical conclusion](../ThreeBody/ReleaseCongruence.lean#L70) applies a single isometry and translation to the whole history. The [lineup map is injective](../ThreeBody/BrakeMap.lean#L88) on the domain of actual labeled distance triples at a specified energy.

Check [continuity at collisions](../ThreeBody/FirstContinuity.lean#L58) separately from injectivity. The underlying [physical continuity statement](../ThreeBody/Landing.lean#L53) is about actual positions. The [domain topology](../ThreeBody/FirstContinuity.lean#L34) uses ordinary convergence of the three measured lengths.

## Checking the inverse at collisions

Read [the three targets](../ThreeBody/AllBinary.lean#L62) with the convention $`(r_{12},r_{23},r_{13})`$. The quantifier $`\exists!`$ ranges over labeled starting lengths with fixed potential, so it counts triangles up to a rigid motion including reflection. Verify the [plane coordinates](../ThreeBody/LineCoordinates.lean#L22), the [open embedding](../ThreeBody/BrakeOpen.lean#L54) and the [positive lower bound on starting area](../ThreeBody/BinaryThickness.lean#L43). The [closure argument](../ThreeBody/BinaryRay.lean#L21) restricts distances to a compact interval away from zero. The [equilateral case](../ThreeBody/BrakeOrigin.lean#L43) supplies a separate starting point for the argument.

## Checking the missing lineups

The [pressure estimate](../ThreeBody/UniformGain.lean#L38) applies at positive times strictly before the lineup. Check its [extension to ordinary endpoints](../ThreeBody/FlightSchedule.lean#L45), the [lower time bound](../ThreeBody/MinimumTime.lean#L18) and the [result for limits](../ThreeBody/UniformExclusion.lean#L24). The last proof assumes positive **final** distances. The [equal-mass example](../ThreeBody/MissingLine.lean#L87) checks energy, angular momentum and contraction in the same units as the excluded spacings.

## Checking one observation before or at alignment

For an observation **before** alignment, inspect [the physical motion](../ThreeBody/NewtonDrop.lean#L49) and both statements for a triangle at [fixed energy](../ThreeBody/InteriorUnique.lean#L67) and [fixed time](../ThreeBody/DatedSnapshot.lean#L48). Their uniqueness clauses identify the full position and velocity functions on the closed physical interval. In the [existence argument](../ThreeBody/SliceCover.lean#L28), check why the [stationary extension](../ThreeBody/SliceShape.lean#L44) cannot supply the requested moving solution. The open and closed image arguments concern the set of all triangle shapes.

**At** alignment, compare the [last-frame definition](../ThreeBody/DatedLine.lean#L27). At a collision there is no finite terminal velocity assumption. [Time and energy](../ThreeBody/TimeEnergy.lean#L56) are ordered by the duration in the same units. Every negative energy works there. [The example](Snapshots.md#the-same-photograph-two-histories) has two independent parts. Lean verifies the bounds. Running `python3 -B checks/verify_snapshot.py` estimates the individual trajectories.

## Inspecting the time estimate

Start with the [motion assumptions](../ThreeBody/FreeMotion.lean#L21) and the [first lineup from initial data](../ThreeBody/InitialLineup.lean#L28). Check the [matrix estimate](../ThreeBody/FreeTrial.lean), the [mass factor](../ThreeBody/TimeFactors.lean#L66), the [strict comparison](../ThreeBody/TimeComparison.lean#L27) and the [example with rational endpoints](../ThreeBody/TimeExample.lean#L34). The check is against a formula that has been transcribed from [Theorem 2.1](https://arxiv.org/pdf/2211.02512#page=4). Matching that transcription to the paper is a human review step.

The [three-case schedule](../ThreeBody/LineSchedule.lean#L85) uses the graph of actual time and energy pairs. For a line of distinct bodies, check the [strict exclusion of the limiting time](../ThreeBody/DelayNecessary.lean#L42) and [existence at every later time](../ThreeBody/DelaySufficient.lean#L52). The [continuity argument](../ThreeBody/LineDelay.lean#L68) treats collision targets by a bound that tends to zero.

## Checking the boundary of the lineup map

The [frontier](../ThreeBody/ClosedLineups.lean#L53) uses the plane of collinear triples. The original starts are triangles. [Adding their limiting positions](../ThreeBody/FlatSources.lean#L84) admits a collinear release with three distinct bodies. [The clock](../ThreeBody/ClosedRelease.lean#L73) is the lifetime of a joint system. [The Newtonian motion stays regular](../ThreeBody/FlatFall.lean#L41) through that time.

Check [how the comparison form is obtained](../ThreeBody/EdgeSupport.lean#L45) before reading the [two-fall comparison](../ThreeBody/SupportClock.lean#L42). [The disk theorem](../ThreeBody/DiskBoundary.lean#L62) identifies the image and its entire frontier. The [three-arc theorem](../ThreeBody/BoundaryArcs.lean#L56) fixes the labels. The [numerical example](LineupBoundary.md#why-the-time-matters) uses an interval implementation of a transverse equation in a different set of coordinates.

## Checking the single cutoff

Read [the statement](../ThreeBody/OneCutoff.lean#L56) and [the physical hypotheses](../ThreeBody/MarkedFall.lean). The proof needs the [maximal joint motion](../ThreeBody/EdgeSupport.lean#L45). [The trace diverges](../ThreeBody/TracePole.lean#L40) at its last instant. A shorter interval could satisfy the support inequalities without reaching that instant.

[The Newtonian reduction](../ThreeBody/FallFocus.lean#L51) supplies each assumption in [the scalar comparison](../ThreeBody/RayTrack.lean). Check the sign of [the factored expression](../ThreeBody/RayIdentity.lean#L20) and the [strict inequality at the last instant](../ThreeBody/RayCompare.lean#L39). The [spacing comparison](../ThreeBody/LineSpacing.lean#L66) applies to all three choices of middle label. The [worked example](OneCutoff.md#an-example-with-equal-masses) separates the exact theorem from the estimated cutoff.

## Checking the close pair

Start with [the initial-spacing statement](../ThreeBody/PairSeries.lean#L46) and [the prescribed final spacing](../ThreeBody/PairInverse.lean#L82). Both refer to limits of releases from rest. Trace the [actual limiting record](../ThreeBody/PairRecord.lean#L71) into the [four equations](../ThreeBody/PairMotion.lean#L62) and the [uniform coefficient bounds](../ThreeBody/PairCoefficients.lean#L60). The cancellation in the [ratio](../ThreeBody/PairUniversal.lean#L55) is needed for the two mass-independent coefficients. The separate [interval program](../checks/verify_close_pair.py) checks finite examples and has its own numerical assumptions.

## Checking all starting angles

Start with [the three initial positions](../ThreeBody/TiltExample.lean#L23). The code orders the masses as distant, first member, second member. The interval script lists the two nearby masses first. Check the [normalization](../ThreeBody/TiltScale.lean#L57), [physical equations](../ThreeBody/TiltLaw.lean#L30), [uniform bounds](../ThreeBody/TiltSeries.lean#L80) and [uniform errors](../ThreeBody/TiltAll.lean#L67). The angle may vary with the separation ratio. Inspect the [eighth power](../ThreeBody/TiltCritical.lean#L57), the [actual collision](../ThreeBody/TiltExistence.lean#L53) and the [ratio of 49](../ThreeBody/TiltComparison.lean#L76) separately. The [interval program](../checks/verify_angles.py) checks only ordinary first alignments and must refuse to assign a middle body when both factors vanish together.

For [uniqueness](../ThreeBody/OrbitUniqueness.lean#L67), check how [Newton’s equations control the outer speed](../ThreeBody/OrbitForce.lean) and how [all binary falls enter the required region](../ThreeBody/OrbitNeighborhood.lean#L58). [Matching the two clocks](../ThreeBody/ObliqueCommonGap.lean#L23) leaves a speed ratio in the equations of the second branch. Inspect [the derivative factors](../ThreeBody/OrbitPullback.lean#L38), [the angular error bound](../ThreeBody/OrbitDifferences.lean#L34) and [the final comparison](../ThreeBody/ObliqueContraction.lean#L74). A finite limit for the inner speed at a collision would be an invalid assumption. The proof uses the limit of its angular momentum instead.

The [cubic angle formula](../ThreeBody/OrbitCubic.lean#L74) and [twelfth-power limit](../ThreeBody/OrbitTwelfth.lean#L22) use the [exact forces](../ThreeBody/OrbitProfile.lean#L39). The coefficient can vanish. Check which cases the [nonzero miss](../ThreeBody/OrbitTwelfth.lean#L58) excludes.

## Checking almost isosceles motion

Start with [the implication that fails](../ThreeBody/EscapeExample.lean#L45). Compare it with [Question 3](References.md#almost-isosceles-motion). Check the [three ordinary accelerations](../ThreeBody/PhysicalForces.lean#L53), [energy in the center-of-mass frame](../ThreeBody/PhysicalData.lean#L55), [angular momentum](../ThreeBody/Momentum.lean#L20) and the [three circles on the shape sphere](../ThreeBody/EscapeSides.lean#L70). The [complete witness](../ThreeBody/EscapeBodies.lean#L26) has both a bounded pair and a body escaping in both directions of time.

The [guide](AlmostSymmetric.md) explains why the proof allows energy to vary when choosing the starting data. Check that the [exceptional set](../ThreeBody/FlyCollision.lean#L77) has zero volume in seven coordinates, that [the physical clock](../ThreeBody/FlyPhysicalTime.lean#L43) is onto, and that the [rescaling](../ThreeBody/EscapeUnits.lean#L27) gives any requested negative energy. For the [family theorem](../ThreeBody/EscapeFamily.lean#L37), follow [two nearby trajectories](../ThreeBody/FlyRetain.lean#L32) along an escaping end. Verify that [both ends can be protected](../ThreeBody/FlyBoth.lean#L23) and [one separation bound works for every start](../ThreeBody/EscapeOpenFastData.lean#L37) in the neighborhood on the fixed surface. Check that the [starting shapes cover an open patch](../ThreeBody/EscapeFamily.lean#L22). The [axiom list](AuditEscape.md) covers both the existence and family arguments.

## Checking the expanding triangle

Compare the [starting values](../ThreeBody/GrowingExample.lean#L21) with [the theorem](../ThreeBody/GrowingMotion.lean#L66). Check that [strict growth](../ThreeBody/GrowingMotion.lean#L37) covers each entire interval, including the final instant. Inspect the [acceleration estimate](../ThreeBody/GrowingTube.lean#L65) and [the proof of the lower time bound](../ThreeBody/GrowingOrder.lean#L58). For a separate numerical check, run `python3 checks/verify_expanding.py`. The [step sizes and results](MovingLineup.md#numerical-check) are independent of the proof.

The general [warning theorem](../ThreeBody/LineSignal.lean#L59) quantifies over exact noncollinear pieces of motion. To check the stability claim, start at the [set of zero-angular-momentum states](../ThreeBody/ImpactTime.lean#L18) and inspect the [time](../ThreeBody/ImpactTime.lean#L38) and [position](../ThreeBody/ImpactContinuity.lean#L26) statements.

## Inspecting direct collapse

Start with [the three physical bodies](../ThreeBody/Incoming.lean#L22) and [the launch theorems](../ThreeBody/PhysicalLaunch.lean#L22). Physical time runs toward the collision. In the [reduced proof](../ThreeBody/Flight.lean#L21) time runs out from the collision. The [equivalence theorem](../ThreeBody/RestoreFall.lean#L77) checks both directions of this translation.

| Subject | Sources |
| --- | --- |
| Physical accelerations and the mass coordinates | [ForceFrame](../ThreeBody/ForceFrame.lean), [PhysicalForces](../ThreeBody/PhysicalForces.lean), [Positions](../ThreeBody/Positions.lean) |
| Reversing and reconstructing physical trajectories | [Incoming](../ThreeBody/Incoming.lean), [RestoreFall](../ThreeBody/RestoreFall.lean) |
| Energy, inward rate, initial derivatives and launch counts | [PhysicalData](../ThreeBody/PhysicalData.lean), [LaunchReadings](../ThreeBody/LaunchReadings.lean), [PhysicalLaunch](../ThreeBody/PhysicalLaunch.lean) |
| Energy conservation, zero spin and endpoint limits | [Flight](../ThreeBody/Flight.lean), [FlightInitial](../ThreeBody/FlightInitial.lean), [FlightEnd](../ThreeBody/FlightEnd.lean) |
| Same time, different energies | [FlightCompare](../ThreeBody/FlightCompare.lean), [Supports](../ThreeBody/Supports.lean) |
| Changing the duration and reversing the test path | [FlightScale](../ThreeBody/FlightScale.lean), [FlightWindow](../ThreeBody/FlightWindow.lean), [Fold](../ThreeBody/Fold.lean) |
| Strict ordering and the two-measurement theorem | [ClockOrder](../ThreeBody/ClockOrder.lean), [DirectPair](../ThreeBody/DirectPair.lean) |
| Minimization for fixed time | [FixedMinimum](../ThreeBody/FixedMinimum.lean), [FixedVariation](../ThreeBody/FixedVariation.lean), [FixedMirror](../ThreeBody/FixedMirror.lean), [FixedBounds](../ThreeBody/FixedBounds.lean) |
| Existence and the incoming velocity convention | [RegularFinish](../ThreeBody/RegularFinish.lean), [FlightExists](../ThreeBody/FlightExists.lean) |
| Continuous dependence | [EndpointSpeeds](../ThreeBody/EndpointSpeeds.lean), [LaunchLimit](../ThreeBody/LaunchLimit.lean), [FlightGraph](../ThreeBody/FlightGraph.lean) |
| Energy and dilation at short and long times | [LongSpeed](../ThreeBody/LongSpeed.lean), [DurationEstimates](../ThreeBody/DurationEstimates.lean) |
| Unique nonnegative prescriptions and multiple negative-energy launches | [InverseLaunch](../ThreeBody/InverseLaunch.lean) |

For the full range of energies, follow the [uniform bound on time](../ThreeBody/TimeWindow.lean#L59), [joint continuity](../ThreeBody/DirectEnergy.lean#L63), [existence and continuity of the minimum](../ThreeBody/EnergyFloor.lean) and [physical velocities at a given energy](../ThreeBody/DirectRange.lean). The [second derivative test](../ThreeBody/CurvatureRange.lean) gives the corresponding measurement thresholds.

The [negative-energy proof](TwoLaunches.md) follows two routes. The [radial comparison](../ThreeBody/KeplerTimes.lean#L72) separates the two time windows. The [change of clock](../ThreeBody/TrialValue.lean#L106) controls the longer trip. Check the [physical theorem](../ThreeBody/TwoNegative.lean#L62) and [scalene example](../ThreeBody/UnequalLaunch.lean#L62) for their precise quantifiers.

The [equilateral guide](RadialLaunches.md) connects the [shape comparison](../ThreeBody/ShapeDrift.lean#L49) to the [velocity test](../ThreeBody/RadialDecision.lean#L73) and [complete count](../ThreeBody/LaunchCounts.lean#L43). Check the [bound on time including earlier lineups](../ThreeBody/PhysicalClock.lean#L44) separately from the [formula for a direct launch](../ThreeBody/RadialFormula.lean#L67).

## Inspecting tests on starting velocities

After the build, `lake env lean --run RunLaunch.lean` runs the [exact examples](ExactLaunch.md). Compare the [input types](../ThreeBody/ExactGeometry.lean) and [meaning of each answer](../ThreeBody/ExactLaunch.lean#L58) with the [Newtonian definitions](StartingData.md#which-motions-count). The [energy examples](../ThreeBody/ExactExamples.lean) and [turning examples](../ThreeBody/TurnExamples.lean) use kernel reduction independently of the command-line interface. The [combined test](../ThreeBody/Assess.lean#L16) includes the [stronger speed comparison](../ThreeBody/RefinedLaunch.lean#L50) and all six orientations of the [side test](Turning.md).

Read [`Sundman.Total`](../ThreeBody/TotalApproach.lean#L30) for the assumptions and [`Sundman.equilateral_test`](../ThreeBody/Equilateral.lean#L84) for a two-way test on the given launch. The [proof guide](StartingData.md) describes where the argument uses continuity across earlier collisions. The test in [`Sundman.EventuallyCollides.test`](../ThreeBody/Equilateral.lean#L27) gives necessary conditions for a wider range of starting triangles.

| Question | Modules |
| --- | --- |
| Comparison across ordinary intervals and the angular momentum inequality | [RegularPieces](../ThreeBody/RegularPieces.lean), [CollapseBarrier](../ThreeBody/CollapseBarrier.lean), [Momentum](../ThreeBody/Momentum.lean) |
| The physical assumptions, conserved quantities and classical motions | [TotalApproach](../ThreeBody/TotalApproach.lean), [Sundman](../ThreeBody/Sundman.lean), [ClassicalFall](../ThreeBody/ClassicalFall.lean) |
| The speed bound, equality case and test for an equilateral start | [ShapeMinimum](../ThreeBody/ShapeMinimum.lean), [RadialBound](../ThreeBody/RadialBound.lean), [PureContraction](../ThreeBody/PureContraction.lean), [Equilateral](../ThreeBody/Equilateral.lean) |
| Time bounds and the exact zero-energy case | [CollapseClock](../ThreeBody/CollapseClock.lean), [ParabolicClock](../ThreeBody/ParabolicClock.lean) |
| Examples with rounded inputs, exact velocities and independent perturbations | [SevenVelocity](../ThreeBody/SevenVelocity.lean), [Scalene](../ThreeBody/Scalene.lean), [UnitTriangle](../ThreeBody/UnitTriangle.lean), [SevenNeighborhood](../ThreeBody/SevenNeighborhood.lean) |

For a changing triangle, [start with the shape test](ShapeRate.md). Check the [change of coordinates](../ThreeBody/ShapeGain.lean#L48), [sign](../ThreeBody/RoundFall.lean#L66), [velocity bound](../ThreeBody/ShapeLaunch.lean#L71), [comparison at two times](../ThreeBody/ShapeDecay.lean#L84) and [limiting shape](../ThreeBody/ShapeLimit.lean#L97). The [unequal-mass example](../ThreeBody/SlowTriangle.lean#L94) gives exact inputs where the sign is right and the speed is too low.

## Checking permanent escape

Skip to [the escape tests](#the-escape-tests) or [the two right triangles](#the-two-right-triangles). For the inverse problem, see [what one collision reveals](#what-one-collision-reveals) and [mass ratios and measurement precision](#mass-ratios-and-measurement-precision).

For the case allowing repeated contacts, start with [the periodic orbit theorem](../ThreeBody/SpaceFlyoutRadialRepeat.lean#L70). Check the [definition of the schedule](../ThreeBody/SpaceFlyoutRadialCalendar.lean#L63) and the [equivalence to a finite search success](../ThreeBody/SpaceFlyoutRadialSearch.lean#L29). The [distance bounds](Axis.md#reproduction) and [halting reduction](Names.md#reproduction) have separate checks. The reduction changes the representation of one speed and supplies valid inputs to the same search.

### Near misses and the distribution of close passes

To check [infinitely many near misses](NearMisses.md), start with [the physical statement](../ThreeBody/SpatialAverageExample.lean#L29). Read [the choice of velocity](../ThreeBody/SpaceFlyoutShootIVT.lean#L42) and [the proof excluding contact](../ThreeBody/SpaceFlyoutShootNever.lean#L36) separately. [The torque calculation](Torque.md) gives the constant at [actual minima](../ThreeBody/SpatialAverageDistance.lean#L31). One command replays all their dependencies after the build.

For [the unique sideways velocity](Tuning.md), [the comparison of two launches](../ThreeBody/SpaceFlyoutLinkMonotone.lean#L55) is the key analytic step. Check [the bound at launch](../ThreeBody/SpaceFlyoutKickBounds.lean#L36) and [the executable accuracy statement](../ThreeBody/SpaceFlyoutTuneWarm.lean#L51). The example prints fourteen rational approximations with an absolute error bound. The [proof audit](AuditTuning.md) covers the functions used to compute them.

```sh
lake build ThreeBody.SpaceFlyoutTuneWarm
lake env lean --run KickRun.lean
lake env leanchecker --fresh ThreeBody.SpaceFlyoutTuneWarm
```

For [the higher-precision calculator](Wave.md#reproduce-the-calculation), review [the polynomial test](../ThreeBody/SpaceFlyoutWaveValidator.lean#L26) and [the conclusion on success](../ThreeBody/SpaceFlyoutWaveRun.lean#L43). Replay the proof with `lake env leanchecker --fresh ThreeBody.SpaceFlyoutWaveRun` after building that module. [The numerical checks](../checks/shooting/README.md#reproducing-the-checks) test the runtime outputs separately.

For the [sensitivity law](Sensitivity.md#reproduction), compare the [equations in regular time](../ThreeBody/SpatialSmoothData.lean#L60) with the [error bound on slopes](../ThreeBody/SpatialSmoothTail.lean#L51) and [the physical-time estimates](../ThreeBody/SpatialSmoothPhysical.lean#L28). Use `lake env leanchecker --fresh ThreeBody.SpatialSmoothResults` after building that module.

For [a prescribed gap](Aiming.md), compare [the count of two](../ThreeBody/SpaceFlyoutPeriInverse.lean#L66) with [the safe branch](../ThreeBody/SpaceFlyoutPeriBranches.lean#L24). Replay `lake env leanchecker --fresh ThreeBody.SpaceFlyoutPeriBox` after building that module. This includes [the rectangle of speeds](../ThreeBody/SpaceFlyoutPeriBox.lean#L44). [The saved program outputs](../checks/shooting/README.md#safe-intervals) have separate checks.

To check [the spacing of collision velocities](Spacing.md#check-the-statements), read [the two limits](../ThreeBody/SpatialSpacingLaws.lean#L29) and [the definition of the smallest separation](../ThreeBody/SpatialSmoothClosest.lean#L26). The key step is the [error from changing the launch for one orbit](../ThreeBody/SpatialSpacingCycle.lean#L62).

For [the probability of a close pass](Chance.md#check-the-proof), inspect [the finite-time visit](../ThreeBody/SpatialTubeEncounter.lean#L24), [why the event is measurable](../ThreeBody/SpatialTubeMeasurable.lean#L25) and [the two-sided length bound](../ThreeBody/SpatialTubeSandwich.lean#L24). The proof is independent of the numerical examples.

To check [which pass comes closest](Closest.md#check-the-proof), start with the [strict change from pass to pass](../ThreeBody/SpaceFlyoutStepsRising.lean#L42) and [all the times at which the pair is closest](../ThreeBody/SpaceFlyoutStepsReport.lean#L29).

For [the wait for a close approach](Waiting.md#check-the-proof), compare the [pass count](../ThreeBody/SpatialWaitLaw.lean#L44) and [physical clock](../ThreeBody/SpatialWaitDistribution.lean#L40) with [the calibrated statement](../ThreeBody/SpatialWaitRecord.lean#L28). Both count launches, including each successful launch only once.

For [the finite forecast](Boxes.md), [build and replay the order-five proof](../checks/wavekernel/README.md). The [12 rejection tests](../ThreeBody/WaveFiveControls.lean) are kernel reductions too. Inspect the [physical deadline and pass numbers](../ThreeBody/SpaceFlyoutMomentsForecast.lean#L40), the [two robust sets of starting values](../ThreeBody/WaveFiveRobust.lean#L31) and [the permitted rounding rules](../ThreeBody/WaveFiveFinite.lean#L24).

For [biased sampling](Sampling.md#check-the-proof), inspect [what local density means](../ThreeBody/SpatialWeightSampling.lean#L21), [the full equivalence](../ThreeBody/SpatialWeightUniform.lean#L50) and [the two ways of drawing the velocity in the counterexample](../ThreeBody/SpatialWeightExample.lean#L21).

For [first and last visits](Windows.md#check-the-proof), inspect [how the distance threshold is defined](../ThreeBody/SpatialProfileTarget.lean#L22), the [physical visit set](../ThreeBody/SpatialProfileVisits.lean#L21) and the [√3 example](../ThreeBody/SpatialProfileQuarter.lean#L28).

For [the 22 collision settings](Precision.md), [replay the order-seven theorem](../checks/moments/README.md#check-the-mathematics-in-lean) and check [the probability bounds](Risk.md). The [two readers](../checks/moments/README.md#compare-the-two-readers) agree on 1,134 test inputs. A [separate simulation](../checks/moments/README.md#try-to-contradict-the-predictions-numerically) checks 188 trajectories, including both sides of all 21 changes of closest pass.

### Repeated collisions and final motion

For [repeated collisions during escape](Recurrence.md#how-to-reproduce-the-checks), run `lake build ThreeBody.SpatialKickRelease` and `lake env leanchecker --fresh ThreeBody.SpatialKickRelease`. Inspect [the launch equivalence](../ThreeBody/SpaceFlyoutCoulombInitial.lean#L56), [the three escape cases](../ThreeBody/SpaceFlyoutCoulombThreeWays.lean#L67), [the physical verdicts for four exact inputs](../ThreeBody/SpaceFlyoutCoulombVerdict.lean#L70) and [the fixed-energy perturbation](../ThreeBody/SpatialKickRelease.lean#L63). [The audit](AuditRecurrence.md) gives the intermediate declarations.

For [the seven types of final motion](FinalMotion.md#reproduce-the-proof) run `lake build ThreeBody.SpaceFlyoutCoulombReadout` and `lake env leanchecker --fresh ThreeBody.SpaceFlyoutCoulombReadout`. Check [the physical and scalar definitions](../ThreeBody/SpaceFlyoutCoulombReadout.lean#L41), [the five ways to diverge](../ThreeBody/SpaceFlyoutCoulombSignatures.lean#L61) and [the equivalence](../ThreeBody/SpaceFlyoutCoulombReadout.lean#L105). The same replay covers [the exact examples of recurrence and its exclusion](LateReturns.md#try-the-examples).

For [one integer at each integer time](SizeSamples.md#check-in-lean), run `lake build ThreeBody.SpaceFlyoutCoulombCadence`. For [the energy and the repeating separation](EnergyRecord.md#check-in-lean) and [mass recovery](Weigh.md#check-in-lean), run `lake build ThreeBody.SpatialSignalWeigh`. This includes the [recurrent collision example](../ThreeBody/SpaceFlyoutCoulombOrbitCases.lean#L75) and the [limiting orbit for slow escape](SlowPair.md). The separate `--readings` option for [the two completed triangle calculations](../checks/series/observations.py) checks [eight additional statements](../Readings.lean).

For [the sharp derivative count for three distances](SideRecord.md#run-the-test-in-lean), run `lake build ThreeBody.SpatialSideIsolated`. This includes the exact comparison program and examples.

To check the [mass and orbit theorems for a recurrent pair](LateWeights.md#check-in-lean), run `lake build ThreeBody.SpatialSignalIdentified`. Inspect `read_twins` for a single local observation, `spectrum` for the possible mass lists and `twins_at_launch` for the full motion. The [audit](AuditLateWeights.md) lists the dependencies.

For [arbitrary masses](OneGraph.md#check-in-lean), build `ThreeBody.SpatialImprintFull`. Inspect `recurrent_tail_iff` and `finite_motion` for the full inverse theorem and `seven_example` for the observation window. Run [the interval calculation](OneGraph.md#check-the-first-collision-numerically) separately to check the first date and recover the masses from the seven quantities.

### What one collision reveals

For [one collision with unequal partners](AxialContact.md#reproduce-the-calculation), build `ThreeBody.SpatialRaySharp`. Check `AxialEvent.alone` and `Fork.seven_short` together, then `Axial.Trial.eight_example` for the observation window. The script `checks/research/axial_record.py` checks the first collision numerically.

For the [sharp mass-ratio limit](AxialThreshold.md#check-the-result), build `ThreeBody.SpatialAliasEnclosure`. Inspect `Ambiguous.universal_iff`, `Ambiguous.beyond` and `Ambiguous.enclosure`. The separate script `checks/research/axial_threshold.py` checks the polynomial bound by interpolation and compares numerical series for two pairs of escaping motions.

For [one collision at any angle](AnyContact.md#check-in-lean), build `ThreeBody.SpatialEveryThreshold`. Inspect `sixteen_orbit`, `sixteen_named` and `one_samples`. The [two checks](AnyContact.md#independent-series-checks) use exact arithmetic for finite series. The Lean proofs cover actual maximal motions.

For [the optimal observation orders](SharpOrders.md#check-the-proofs), build `ThreeBody.SpatialFourthUniversal`. Inspect `fixed_iff`, `Fork.sixteen_sharp`, `Ambiguous.minimum` and `FourthBand.orbit`. The [independent series check](../checks/research/impact_orders.py) compares orders 12, 13 and 14.

For [the count of possible orbits](TwoOrbits.md#review-the-result), build `ThreeBody.SpatialDoubleWitness`. Check `Double.Trial.two`, `Double.Trial.four_free` and `Magic.sharp_free`. The two scripts compare higher coefficients independently.

For [the angle test](AngleTest.md#check-the-proof), build `ThreeBody.SpatialSweepTest`. Check `Double.Trial.separates`, `Double.Trial.unique_high`, `Double.Trial.unique_sweep` and `Magic.sharp17_free`.

For [collision data and a tie through 19](CollisionData.md#check-the-result), build `ThreeBody.SpatialLiftCount`. Check `ContactSeries.Lift.criterion` and `ContactSeries.Lift.Pair.nineteen`. The [exact Python check](../checks/research/impact_masses.py) independently calculates the difference at order 20.

For [the sharp orders for angular change and equal colliding partners](SharpAngles.md#check-the-proofs), build `ThreeBody.SpatialSplitEqual`. In `ContactSeries` check `Lift.TurningRay.sharp`, `Lift.Crossing.sharp` and `PairEnergy.both`.

### How many measurements distinguish two motions?

For [the comparison at any instant and the test for a proposed list](AllOrders.md#check-the-proofs), build `ThreeBody.SpatialAllRowsExample`. In `ContactSeries.Lift` check `universal`, `least`, `common_motion`, `false_extension` and `Example.exact_record`. [Independent calculations](../checks/README.md#collision-coefficients-at-any-order) compare exact rational coefficients.

For [two orbits matching through order 23](LongMatch.md#check-the-proofs), build `ThreeBody.SpatialLongMatchExamples`. In `ContactSeries` check `Program.ProofBox.twenty_three`, `Program.ProofBox.ambiguity`, `Lift.least_orders` and `Lift.Resolution.sharp_examples`. The [independent checks](../checks/README.md#two-orbits-through-order-23) use Python’s standard library.

For [opposite signs of energy and the accuracy of size measurements](HiddenEnergy.md#check-the-proofs), build `ThreeBody.SpatialHiddenEnergyExamples`. Check `Program.ProofBox.Free.no_sign_test`, `Lift.Hidden.examples` and `Lift.Measurement.all_pairs` in `ContactSeries`. The [two Python checks](../checks/README.md#opposite-energy-signs) reproduce the proposed certificates and check the bounds independently.

For [three orbits from one collision record and optimal sampling](ThreeChoices.md#check-the-proofs), build `ThreeBody.SpatialWindowSharpBudget`. Check `Lift.Measurement.three_cases` and `Lift.Measurement.Sharp.optimal` in `ContactSeries`. The [optional script](../checks/README.md#three-alternatives-at-a-collision) reproduces the two certificates.

For [the first order that gives a finite list of orbits](FiniteOrbits.md#check-the-proofs), build `ThreeBody.SpatialShortSparse`. Check `Counts.finite_orbits`, `Continuum.least_order`, `Resolve.noisy` and `Resolve.optimal` in `Impact.ContactSeries.Lift`.

For [the five, three and two orbit examples](MoreOrbits.md#check-the-proofs), build `ThreeBody.SpatialTrialsWorst`. Check `Batch.five_records`, `Batch.three_records`, `Known.exactly_twenty` and `Lift.Trials.worst`. The [Python scripts](../checks/README.md#five-motions-and-a-pair-with-fixed-masses) regenerate the certificates.

For [the sharp order with the masses known](Twenty.md#check-the-proofs), build `ThreeBody.SpaceFlyoutCoulombImpactKnownSharp`. In `Impact.ContactSeries.Resolution`, check `twenty_orbit`, `sixteen_iff`, `Frame.impossible` and `sharp`. The [additional calculation](../checks/README.md#the-order-20-cutoff) uses rational arithmetic and an independent subdivision.

For [the test at order 15](FreeDirection.md#check-the-proofs), build `ThreeBody.SpatialPrefixDichotomy`. In `Impact.ContactSeries.Lift.Prefix`, check `physical`, `one_interval`, `explicit` and `finite_orbits`.

For [the nine-coefficient result](NineNumbers.md#check-the-proofs), build `ThreeBody.SpatialSimilarityLeast`. Check `MeasurementDimension.adaptive` and, in `Impact.ContactSeries.Lift`, check `Sparse.nine_enough`, `Window.physical`, `Similarity.any_policy` and `Similarity.least`.

For [time symmetry](Reversal.md#check-the-proofs), build `ThreeBody.SpatialTimeMirrorCheck`. In `Impact.ContactSeries.Lift` check `Mirror.iff_test`, `Mirror.both`, `Mirror.nineteen`, `Dates.first_iff`, `Dates.rising` and `Dates.stationary`. [Two arithmetic checks](../checks/README.md#the-order-19-example) compare the proof data and recompute the coefficients at nearby rational points.

### Mass ratios and measurement precision

For [the least order for a mass list](MassTest.md#check-the-proofs), build `ThreeBody.SpatialMassInputsExamples`. Check `Resolution.Locator.rational_test`, `Resolution.all_cutoffs`, `ThreeBody.Space.RootSigns.Classify.order_ok` and `Lift.Prescribed.solver`. [The calculator](../MassOrder.lean) uses the Lean interpreter. [Separate tests](../checks/README.md#the-mass-calculator) exercise the runtime and the input parser.

For [the sharp count of exceptional mass ratios](ThreeRatios.md#check-the-proofs), build `ThreeBody.SpaceRarityPhase`. Check `Rarity.catalogue`, `Rarity.at_most_three`, `Rarity.sharp`, `Rarity.diagram` and `Diagram.read`. [Two separate calculations](../checks/README.md#the-three-exceptions) reproduce the modular data and give tighter numerical enclosures.

For [the degree and number of polynomial signs](TwoSigns.md#check-the-proofs), build `ThreeBody.SpaceRarityPhysicalTests`. Check `Diagram.degree`, `Diagram.irrational`, `Cut.precision`, `Cut.Input.correct` and `Cut.optimal`. [The optional generator](../checks/README.md#checking-the-transition-polynomial) reproduces the elimination and finite field data.

For [the sharp error limit on measuring this ratio](MassPrecision.md#check-the-proofs), build `ThreeBody.SpatialFareyWitness`. Check `sharp`, `work`, `scale`, `all_replies`, `refine_until`, `witnessed` and `all_orders` in the `Farey` namespace. [The direct search](../checks/README.md#checking-the-measurement-limit) tests the executable functions.

For [the exact number of exceptional masses](LightSplit.md#check-the-proofs), build `ThreeBody.SpatialShareNoise`. Check `splits`, `Splits.count`, `Splits.unique`, `ListAt.read` and `ListAt.realize`. For the effect of rounding check `Reading.binary`, `Reading.decimal` and `Reading.sharp`. [The interval calculation](../checks/README.md#checking-the-two-changes-in-the-count) checks the locations separately.

For [the complete rounding rule](Rounding.md#check-the-proofs), build `ThreeBody.SpatialRoundingHistory`. Check `Grid.valid`, `Grid.history`, `Grid.bridge`, `Grid.six`, `Grid.same_limit` and `Grid.blocks` under `Rarity.Reading`. [The comparison script](../checks/README.md#checking-direct-rounding) checks 62 examples against the program.

For [the full mass diagram](Thresholds.md#check-the-proofs), build `ThreeBody.SpatialTransferBoundary`. Check `order_sixteen`, `full_diagram`, `Arc.best` and `Arc.Best.uniform`. For the effect of one mass unit and of reading a finite number of digits, check `Transfer.transfer`, `Transfer.precision`, `Transfer.boundary` and `Transfer.finite_iff`.

For [the sharp threshold](CriticalMass.md#check-the-proofs), build `ThreeBody.SpatialMassBandRule`. Check `optimum`, `Optimal.unique`, `Optimal.bounds`, `MassBand.diagram` and `MassBand.Window.motion`. The [two Python scripts](../checks/README.md#checking-the-critical-mass-ratio) check the digits and selected examples separately.

For [all 500,000 integer splits](MillionSplits.md#run-the-checks), build `ThreeBody.SpatialMassProbeMillion`. Check `MassProbe.Fence.all_masses`, `MassProbe.marks6`, `MassProbe.marks78`, `MassProbe.marks214` and `MassProbe.million`. Lean checks the comparisons directly in the kernel.

For [the search over integer splits](GridSearch.md#check-the-proof), build `ThreeBody.SpatialSplitSearchLimit`. Check `SplitSearch.classify`, `exact_count`, `calls` and `at_most_thirty_four` in the same namespace. Run `python3 -B checks/research/impact_grid.py --run` for a separate comparison with the executable.

For [the exact cutoff and the obstruction to radicals](CriticalAlgebra.md#check-in-lean), build `ThreeBody.SpatialCriticalThreshold`. Check `Critical.physical_threshold`, `Mod71.group_401` and `Critical.Mix.radicals_iff_proportional`. The [two arithmetic checks](CriticalAlgebra.md#independent-arithmetic-checks) run separately.

### Reconstruction and symmetry

For [six known-mass readings and one nearby size measurement](SixNumbers.md#check-the-proofs), build `ThreeBody.SpatialSampleFive`. Check `Weighed.Prior.six` for the minimum question count, `Many.sharp` for 24 alternatives, `Sample.Sharp.iff` for the noise model and `Sample.all_five` for the five possible exponents.

For [the minimum number of symmetry readings](ThreeNumbers.md#check-the-proofs), build `ThreeBody.SpatialParityComparison`. Check `SymmetryQueries.minimum` for any two adaptive queries with unknown masses. For a fixed mass list with at least two different masses, `Parity.seventh` compares an ordinary observation with an extra coefficient after the six prescribed orders.

To compare two launches directly, build `ThreeBody.SpatialScaleObservation` and [run the five evaluations](OrbitTest.md#run-the-examples). Check `whole` for the exact program, `simultaneous` for countably many rational starts, `early` for positive margins before a deadline, and `limitation` for two different motions that give the same readings.

Run `lake build ThreeBody.SpatialWeighRelease` for [the six-reading mass solver](SixReadings.md#run-the-solver-in-lean), the two right triangles and the uniqueness theorem for moving triangles.

Run `lake build ThreeBody.SpatialSignalImpact` for [the collision measurements and examples](ImpactRecord.md#check-in-lean). [The independent interval calculation](ImpactRecord.md#independent-numerical-check) gives decimal estimates of the two collision times.

Run `lake build ThreeBody.SpatialCongruenceCount` for [the reference frame, planar and scaling results](SameMotion.md#count-the-possibilities-in-lean). The [separate symbolic check](SameMotion.md#independent-symbolic-check) computes the size of the differences directly from Newton’s equations.

For the [finite test comparing complete size records](FiniteRecord.md#check-in-lean), run `lake build ThreeBody.SpatialSignalLaunch`. The [audit](AuditFiniteRecord.md) covers the uniform existence theorem. The numerical upper bound is outside Lean.

### Collisions after a change of velocity

For [the two colliding velocities](VelocitySphere.md#check-in-lean) and [the limit on deciding contact](FixedData.md#check-in-lean), run `lake build ThreeBody.SpatialShearExplicit`. Check that [the level](../ThreeBody/SpatialShearShell.lean#L42) includes the expansion rate at launch, that the [same level holds at every precision](../ThreeBody/SpatialShearDecode.lean#L64), and that [an exact packet suffices](../ThreeBody/SpatialShearExplicit.lean#L42).

For [the near triple collapse](NearCollapse.md#check-the-proofs), build `ThreeBody.SpatialTripleLimitExample`. Check `TripleLimit.common` and `TripleLimit.million` for the physical estimates. For velocities supplied by programs, inspect `TripleLimit.accuracy`, `TripleLimit.limits` and `TripleLimit.rational_problem`.

For [final rotation](Spin.md), compare [the physical specification](../ThreeBody/SpaceFlyoutShiftSpecification.lean#L41) with [the two directions of the calculation](../ThreeBody/SpaceFlyoutShiftBatch.lean#L47). The error estimate [extends through collision launches](../ThreeBody/SpaceFlyoutShiftDensity.lean#L33). [Replay the proof or cross-check the output](../checks/wave/README.md) separately.

To check [the collision classification](Collisions.md#reproduction), compare the [statements for every launch](../ThreeBody/SpatialTuneCatalog.lean#L29) with the [proof that all minima are counted](../ThreeBody/SpatialTunePasses.lean#L48) and the [bound across two clocks](../ThreeBody/SpatialTuneSecant.lean#L44). The [rational example](../ThreeBody/SpatialTuneExample.lean#L57) uses a separate estimate for the limiting velocity.

```sh
lake build ThreeBody.SpatialTuneResults
lake env leanchecker --fresh ThreeBody.SpatialTuneResults
```

The near-miss and distance proofs can also be replayed separately.

```sh
lake env leanchecker --fresh ThreeBody.SpatialAverageExample
```

For [fixed energy and angular momentum](Integrals.md), read the [launch conditions](../ThreeBody/SpaceFlyoutSlopeApproach.lean#L34), [signed component estimate](../ThreeBody/SpaceFlyoutSlopeMiss.lean#L44), [physical conclusions](../ThreeBody/SpatialAverageLevels.lean#L50) and [bounds from the starting gap](../ThreeBody/SpatialAverageGaps.lean#L30). To include these proofs in the replay, use `lake env leanchecker --fresh ThreeBody.SpatialAverageSmall` after building that module.

### The escape tests

For the [six comparisons](Detection.md), first read the definition of [the outcome](../ThreeBody/SpaceFlyoutHyperbolic.lean#L22). Compare [sufficiency at one observation](../ThreeBody/SpaceFlyoutEquivalence.lean#L69) with [necessity at all sufficiently late observations](../ThreeBody/SpaceFlyoutRecognition.lean#L26). The [proof for the two exact launches](../Observations.lean) uses both numerical builds. [Run the combined check](Detection.md#check-the-observation-times) to see the four additional axiom reports.

To check the [search from initial data](Detector.md), read [the statement for rational inputs](../ThreeBody/SpaceFlyoutRational.lean#L86) and [the proof for real inputs](../ThreeBody/SpaceFlyoutSearch.lean#L58). The [direct launch example](../ThreeBody/SpatialKeplerExample.lean#L55) is in the kernel. The other [demonstration runs](Detector.md#what-the-kernel-checks) use the Lean interpreter. Check the [extra inverse power of time](PairEnergy.md#where-the-extra-power-of-time-comes-from) in the energy estimate by differentiating the corrected energy.

For the [limiting orbit](Kepler.md), start with [the exact conclusion](../ThreeBody/SpatialKeplerRecognition.lean#L41). In the proof, [the phase bound](../ThreeBody/SpatialKeplerPhase.lean#L51) fixes the point on the orbit. [Uniqueness](../ThreeBody/SpatialKeplerAsymptote.lean#L51) requires only agreement in position up to an error tending to zero.

For the [speed intervals](Speeds.md#reproduction), check the definition of [relative speed](../ThreeBody/SpatialPassageSides.lean#L40) and the order of the quantifiers in [Sweep](../ThreeBody/SpatialPassageRecurrent.lean#L30). The low and high times work for all three pairs. Each intermediate value has its own time. [The joined build](Kepler.md#reproduction) includes both certified finite calculations.

For [changes in the distances](Reversals.md#reproduction), compare [the exact criterion](../ThreeBody/SpatialSightCriterion.lean#L55) with [the two alternatives for a fixed companion](../ThreeBody/SpatialSightObserve.lean#L39). [The last step](../ThreeBody/SpatialSightRecord.lean#L42) forces a local minimum and maximum of the physical distance.

For the [search that permits collisions](Ejection.md), check [the negative-energy hypothesis](../ThreeBody/SpaceFlyoutFinder.lean#L122), [the surviving velocity at a collision](../ThreeBody/SpaceFlyoutSpectator.lean#L72) and [the criterion on the regularized variables](../ThreeBody/SpaceFlyoutContactRead.lean#L61). The example proves [existence of a collision in each window](../ThreeBody/SpaceFlyoutHitReports.lean#L51) without supplying its exact numerical time.

For [the search at every energy](Bounded.md), compare [the physical outcome](../ThreeBody/SpaceFlyoutRay.lean#L23) with [the search from initial data](../ThreeBody/SpaceFlyoutPartition.lean#L119). Lean also checks [the three launch verdicts](../ThreeBody/SpaceFlyoutLiterals.lean#L63) and [infinitely many collisions for the family](../ThreeBody/SpaceFlyoutEverySpeed.lean#L77). To check the [two-reading test](Bounded.md#two-measurements-without-naming-the-escaping-body), examine [the directions of the rounding inequalities](../ThreeBody/SpaceFlyoutResolution.lean#L69).

For the [sharper one-observation test](Work.md), check the [simultaneous maximum](../ThreeBody/SpatialEscapeExact.lean#L30), the [strict speed gain](../ThreeBody/SpatialEscapeGain.lean#L37) and the [equivalence between one selected cutoff and all cutoffs](../ThreeBody/SpatialEscapeMinimum.lean#L89). [The case with both equalities](../ThreeBody/SpatialEscapeEquality.lean#L71) needs no external computation. The [library audit](AuditWork.md) lists the steps.

### The two right triangles

For [Burrau’s triangle](Burrau.md#reproduce-the-calculation), the [full kernel route](Kernel.md#reproduction) proves all 3,896 numerical steps. Two additional calculations use a [short Python program](../checks/burrau/README.md) and a [Lean reader](Burrau.md#lean-route). These two checks run outside the kernel.

Inspect [`burrau_plane`](../BurrauKernel.lean#L163) for the final statement, [`Radix.checked`](../BurrauKernel.lean#L97) for the complete numerical proof and [the library audit](AuditRadix.md) for the reusable results. The [large verification run](Kernel.md#reproduction) replays each block and the final theorems separately. To review the infinite part alone, start with [`of_rectangles`](../ThreeBody/SpatialBurrauRectangles.lean). Its hypotheses describe what a different validated integration needs to prove.

The [spatial proof](../BurrauKernel.lean#L124) allows errors of $`2^{-1200}`$ per component. [`Permanent`](../ThreeBody/SpatialBurrauPermanent.lean) specifies the physical conclusions for motion in three dimensions. Check the [18-coordinate box](../ThreeBody/SpatialBurrauPerturb.lean), [time reversal](../ThreeBody/SpatialBurrauBoth.lean) and [long-term estimates](AuditRobustEscape.md) separately.

For the [limiting ellipse](Ellipse.md), compare the [two-unit window](../ThreeBody/SpatialBurrauTwoUnits.lean) with the [first angular estimate](../ThreeBody/SpatialBurrauWindows.lean). [The joint proof](../ThreeBody/SpatialBurrauJoint.lean) sharpens the escape rate for the same motion. [Replay the extra statements](Kernel.md#the-escape-speed-and-two-unit-windows) against the full Burrau proof.

For the [36–77–85 triangle](RightTriangle.md), check [the starting data](../ThreeBody/SpaceFlyoutInput.lean), the [two escape tests](Escape.md), the [calculation at time 67](../ThreeBody/SpaceFlyoutCompare.lean) and [the final theorem](../RightTriangle.lean#L15). Compare the [additional angular condition](../ThreeBody/SpatialTidalTerminal.lean#L94) with [Lemma 6 of the September report](Escape.md#comparison-with-lemma-6). The [proof list](AuditDeparture.md) covers the reusable results.

The [wider family of launches](Early.md) has a separate [reproduction guide](../checks/burrau/spatial/README.md) and [axiom list](AuditEarly.md). Inspect [`Enclosure`](../ThreeBody/SpatialBurrauEarlyEnclosure.lean) for the mathematical input from the Python calculation. The [handoff check](../checks/burrau/spatial/controls.py) compares the printed numbers to the Lean source and tests damaged endpoints.

## Checking the seven-pass calculation

For every velocity multiplier between −2 and 2, start with the [physical theorem](../ThreeBody/SpatialRibbonResult.lean), the [definition of a measurement](../ThreeBody/SpatialRibbonRecord.lean) and the [proof that the program can read one step at a time](../ThreeBody/SpatialRibbonStream.lean). The [480-step calculation](../checks/README.md#checking-the-full-speed-range) is an executable check. The kernel verifies the implications of acceptance. Compare [the ambiguity of a single reading](../ThreeBody/SpatialRibbonAmbiguous.lean) with the [bounds from two or more readings](../ThreeBody/SpatialRibbonRecovery.lean).

For [exact identification](Secants.md), the [second evaluation](../checks/README.md#checking-changes-in-the-errors) must accept the same list of steps. Check [which inputs are held fixed](../ThreeBody/SpatialRibbonFixed.lean), [the physical definition of each reading](../ThreeBody/SpatialRibbonMeasured.lean) and [the two-sided inequality](../ThreeBody/SpatialRibbonExact.lean). The [sharp limit](../ThreeBody/SpatialRibbonSeparation.lean) includes a construction of an ambiguous report when too many entries are lost.

For the original input, [start with the actual run](../checks/README.md#following-the-orbit-to-time-12). Inspect the [step test](../ThreeBody/SpaceNewtonPanel.lean#L52), [continuous enclosure](../ThreeBody/SpaceNewtonVerify.lean#L61), [whole interval](../ThreeBody/SpaceNewtonProblem.lean#L53) and [fixed starting data and error limits](../ThreeBody/SpaceNewtonTwelve.lean#L84). The kernel checks the theorem about every accepted file. The large file itself is tested by running the Lean program. The [second numerical check](Twelve.md#how-we-checked-the-seven-passes) only uses the position polynomials to recover the motion.

For the [encounter tests](../checks/README.md#counting-all-seven-encounters), check the definition of [a visit](../ThreeBody/SpaceNewtonEventEpisodes.lean#L33), [the seven-visit conclusion](../ThreeBody/SpaceNewtonEventResult.lean#L64) and [comparison with the predictions](../ThreeBody/SpatialNominalResult.lean#L49). The [audit](AuditEncounters.md) lists all supporting declarations. Both files of 478 steps passed the program and 85 deliberate changes to each were rejected.

The [longer calculation](LongRun.md) uses the same starting conditions. Compare the [full and streaming statements](../ThreeBody/SpatialLongConfirm.lean#L41). Check how [the shorter lists follow](../ThreeBody/SpatialLongHistory.lean#L45) and how [the global minimum](../ThreeBody/SpatialGlobalClosest.lean) accounts for the endpoints. The [instructions](../checks/README.md#checking-the-longer-trajectories) give the file hashes and negative tests.

For the [timing test](../checks/README.md#checking-entry-and-exit-times), check the [exact meaning of a crossing](../ThreeBody/SpaceNewtonSurfaceNumber.lean#L41), the [profile of each visit](../ThreeBody/SpaceNewtonSurfaceProfile.lean#L42), the [sum of the durations](../ThreeBody/SpatialVisitDuration.lean#L46) and [all conclusions for time 49](../ThreeBody/SpatialTimingResult.lean#L49).

For [changes to all 22 inputs](Families.md), inspect the [initial box](../ThreeBody/SpatialFamilyLaw.lean#L30), [product bounds](../ThreeBody/SpatialFamilyProducts.lean#L32), [force error](../ThreeBody/SpaceNewtonTightBudget.lean#L57), [comparison argument](../ThreeBody/SpaceNewtonTightCompare.lean#L57) and [theorem for every launch in the box](../ThreeBody/SpatialFamilyTest.lean#L59). The [two different generators](../checks/README.md#changing-all-the-inputs) share one Lean check.

The [two checks of the speed formulas](Predictions.md) use the same [polynomial estimates](../ThreeBody/SpatialResponseSlope.lean#L47). The [version with scalar errors](../checks/README.md#checking-the-speed-formulas) uses a smaller range of initial speeds. The [version that tracks the direction of errors](../checks/README.md#tracking-signed-errors) checks 21 response curves per step and covers a wider range. Read [the conclusion for the motion](../ThreeBody/SpatialTransportPredictions.lean#L31) to see which inputs may vary at the same time.

Read [the calculation and its limits](Seven.md). The following modules check the data and a conditional counting argument.

| Subject | Sources |
| --- | --- |
| Coefficient and interval arithmetic | [SevenArithmetic](../ThreeBody/SevenArithmetic.lean), [SevenChecks](../ThreeBody/SevenChecks.lean) |
| Exact reported data, kernel checks and resulting bounds | [SevenData](../ThreeBody/SevenData.lean), [SevenDigits](../ThreeBody/SevenDigits.lean), [SevenTable](../ThreeBody/SevenTable.lean) |
| Bracket, change of time and conditional event count | [SevenMinimum](../ThreeBody/SevenMinimum.lean), [SevenClock](../ThreeBody/SevenClock.lean), [SevenCount](../ThreeBody/SevenCount.lean) |
| Work formulas and polynomial rounding | [SevenPlan](../ThreeBody/SevenPlan.lean), [SevenAccuracy](../ThreeBody/SevenAccuracy.lean) |
| Signed intervals and the two stopping conditions | [SevenBisect](../ThreeBody/SevenBisect.lean), [SevenRefine](../ThreeBody/SevenRefine.lean) |
| Physical clock, scan and conditional 40-bit budget | [SevenGrid](../ThreeBody/SevenGrid.lean), [SevenScan](../ThreeBody/SevenScan.lean), [SevenOutput](../ThreeBody/SevenOutput.lean) |
| Coefficient sums for the independent changes to the inputs | [SevenCube](../ThreeBody/SevenCube.lean) |
| All 3,850 coefficients and the twelve-coordinate projection | [ReadingSource](../ThreeBody/ReadingSource.lean), [ReadingProjection](../ThreeBody/ReadingProjection.lean) |
| All 91 bounds and recovery for the polynomial model | [ReadingCatalogue](../ThreeBody/ReadingCatalogue.lean), [ReadingPolynomial](../ThreeBody/ReadingPolynomial.lean), [ReadingForward](../ThreeBody/ReadingForward.lean) |

The [budget proof](EncounterBudget.md) lists all required conditions. The [response table](data/response_cube.json) is separate from the common-multiplier calculation. Python 3.10 or later can verify its arithmetic with no external packages.

```sh
python3 -B docs/data/check_readings.py
```

This [check](data/check_readings.py) compares the raw data to the Lean inputs and reproduces the [91 matrix estimates](Measurements.md#checking-the-numerical-bounds). It uses exact fractions for the comparisons. It does not validate the differential equations or numerical integration.

For [the Lean proof and negative tests](ReadingTable.md#check-in-lean), build `ThreeBody.ReadingForward`. Run `python3 -B checks/research/encounter_witnesses.py` to regenerate and compare the data in the repository. The physical interpretation requires [derivative estimates](ReadingTable.md#what-the-physical-problem-still-needs).

## Checking adaptive recovery

Use the [reproduction commands](../checks/README.md#improving-the-launch-estimate) and inspect [the example](Refine.md). [`Sample.close`](../ThreeBody/SpatialRibbonReference.lean) relates an accepted reference to the exact measurements. [`whole_test`](../ThreeBody/SpatialRibbonReconstruct.lean) treats the observations themselves as the output of a separate physical calculation. [`arbitrary_precision`](../ThreeBody/SpatialRibbonCorrections.lean) allows missing labels as well as arbitrary values in some retained slots. See the [audit](AuditRefine.md) for the complete list.

## Inspecting the measurement results

| Subject | Sources |
| --- | --- |
| Direct collapse and the first two right derivatives of squared size | [MomentTrace](../ThreeBody/MomentTrace.lean), [TraceLaunch](../ThreeBody/TraceLaunch.lean) |
| Conditional reconstruction from encounter measurements | [ReadingInverse](../ThreeBody/ReadingInverse.lean), [ReadingErrors](../ThreeBody/ReadingErrors.lean) |

Read the [measurement guide](Measurements.md) for the information that must be known in advance. The encounter result requires derivative bounds for every retained selection.

## Reading the Euler statements

| File | Start with | What to inspect |
| --- | --- | --- |
| [Model](../ThreeBody/Model.lean) | `Euler`, `support_weighted` | Positive pair coefficients, mixed moment, lower bound |
| [Action](../ThreeBody/Action.lean) | `Euler.Finite`, `Euler.Minimizes`, `lower_bound` | Absolutely continuous paths, derivatives almost everywhere, arbitrary durations |
| [Orbit](../ThreeBody/Orbit.lean) | `Ray`, `axis_attains` | What follows from the ejection law, including endpoint integrability |
| [Parabolic](../ThreeBody/Parabolic.lean) | `parabolic` | The explicit zero-energy solution |
| [Hardy](../ThreeBody/Hardy.lean) | `Test.ac`, `Test.ae_deriv`, `Test.negative` | Compact perturbation and endpoint jumps |
| [Window](../ThreeBody/Window.lean) | `Ray.strong_window` | The orbital interval on which the strict test applies |
| [Loss](../ThreeBody/Loss.lean) | `transverse_drop`, `uniform_loss` | Exact nonlinear change and common positive amplitude |
| [Necessity](../ThreeBody/Necessity.lean) | `destabilize`, `minimizes_iff` | The finite, strictly cheaper path and the converse |
| [Coordinates](../ThreeBody/Coordinates.lean) | `Gaps`, `isometry`, `potential_eq` | The physical mass metric, balance and coordinate map |
| [Physical](../ThreeBody/Physical.lean) | `Admissible`, `Least`, `least_iff` | All admissible relative paths correspond in both directions |
| [Masses](../ThreeBody/Masses.lean) | `Masses.exists_euler`, `inertia`, `potential` | Existence for arbitrary masses and removal of center-of-mass motion |
| [Newton](../ThreeBody/Newton.lean) | `Masses.central`, `Masses.newton` | The relative Newton equations away from collision |
| [Clock](../ThreeBody/Clock.lean) | `Clock.ray`, `Clock.reaches`, `Gaps.all_energies` | Construction at any nonnegative energy and any target radius |
| [Symmetric](../ThreeBody/Symmetric.lean) | `Outer.represents`, `Outer.sharp` | Physical masses $`1,m,1`$ and the sharp threshold |

In Lean, division by zero is total. Both definitions of admissibility explicitly require that all three separations be nonzero almost everywhere. This prevents a path from spending a positive amount of time in collision and obtaining spurious zero potential. At the initial collision the differential equation is imposed only on the open time interval.

The formulas use relative positions and velocities. `Masses.inertia` checks the kinetic decomposition that separates uniform translation. The existence theorem for an Euler shape requires no numerical root finder. It does not assert uniqueness of that root. The criterion applies to every balanced, normalized pair of positive gaps.
