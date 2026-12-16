# How much work does a three-body forecast take?

[Project](../README.md) · [Seven-pass budget in Lean](EncounterBudget.md) · [Reproduce the examples](../checks/README.md) · [Technical drafts](drafts/README.md#prediction-and-computational-cost)

There are three different jobs here. A forecast might ask where the bodies will be at noon, how often two bodies came close before noon, or for a list of every such encounter. A tight pair can orbit many times while the third body barely affects it. In that case, computing one answer may cost far less than printing the whole list.

**A finite position calculation exists at every time inside the flight.** The [series theorem](Series.md) gives a test for the requested accuracy. A [second proof](Steps.md) bounds the error over any chosen number of short steps. Covering a chosen interval of ordinary time can take many such steps. For nonzero angular momentum an [upper bound on the second clock](Horizon.md) follows directly from the physical inputs. So does a [limit on the total number of series terms](Plan.md). A [shared table](Reuse.md) answers as many time queries as needed. Even with that saving, the guaranteed table can be far too large for use in practice. A count of every close pass in between requires a different argument.

For the [four examples you can run](Motion.md), the program encloses quantities over the requested time interval. [Uncertain starting data](Uncertainty.md) require separate estimates.

The [Lean program](Cartesian.md) takes the physical starting data and returns all nine coordinates. Its [twelve tests](Cartesian.md#what-we-ran) cover short times. A distant event can require much more work.

## Two limits on prediction

**Speed with explicit fractions.** [Doron-Arad and Mossel, Theorem 1](https://arxiv.org/pdf/2612.22767#page=4), report that even a rough approximation of one pair distance is PSPACE-hard. That means an efficient solution in every case would give efficient solutions to every problem solvable with polynomial memory. Their construction allows rational inputs and planar motion with no collisions through a fixed prediction time. Under the usual assumption that P and PSPACE differ, there is no polynomial-time algorithm for all such inputs. This still allows fast calculations on particular families. The [authors discuss](https://arxiv.org/pdf/2612.22767#page=7) the separate question of fixing the whole initial system and varying only the time.

**Deciding whether the motion exists at the requested time.** In [a family of nearly collapsing triangles](NearCollapse.md), the velocities are rational, supplied by a program that can answer requests for any precision. The estimates eventually become exact. Lean proves that no always-terminating algorithm can decide from those programs whether a triple collision happens before time one. This question is easy on the same family if we get the actual fractions up front.

## Three experiments with different starting conditions

### Seven close passes

**Conditional Lean proof and separate numerical results.** Three bodies of masses 3, 4 and 5 exchange partners. The [two numerical runs](ResearchMap.md#4-what-happens-after-repeated-close-encounters) found seven local minima below a distance of 0.6 before time 12. The closest was about 0.00853.

A proposed solver uses a calculation over a small range of starting data to set a budget for later runs anywhere in that range. At 40 bits, the [Lean proof](EncounterBudget.md) checks the count and a limit of 1,194 state evaluations if the required interval estimates hold. It also checks a count of 828,364,320 individual coefficient products.

The [family calculation](drafts/priced_seven.md) and the [connection to the numerical solver](drafts/global_enclosures.md) still need independent verification. The cost of preparing the family is outside that budget. A test that used only the original input values, before computing even one reference motion, would be stronger.

### A near miss that leaves a bound pair

**Reported calculation.** Use the same masses and positions, but change the velocities. Start with the direct launch that gives triple collision at time 1. Reflect its velocity by a tiny amount while preserving energy, angular momentum and the initial rate of shrinkage.

The [calculation on two grids](drafts/forecast_tests.md#a-close-triple-approach-with-902-pair-minima) reports a change of about $`7.31\times10^{-24}`$ in the mass-weighted velocity. The modified system misses total collision. The bodies of masses 3 and 5 stay bound to each other and their distance reaches **902 local minima** before time 1.

Those are minima of one pair, with no distance cutoff. The seven-pass experiment counted all pairs below a cutoff. The two totals answer different questions. The full two-grid calculation is outside the included replays.

### A pair with a very distant third body

**Reproducible calculation.** In each of two special examples the inner pair reaches **699,970,842,190** local minima between time zero and $`2^{40}`$. The third body starts $`2^{96}`$ units from the pair’s center of mass. In one example the pair has unequal masses and stays apart. In the other it undergoes repeated two-body collisions.

The [replay](../checks/research/verify_cycle_jump.py) computes an expansion that includes the third body’s pull. It brackets the time of the last minimum before the deadline and the first one after it. For the unequal pair those times round to 1,099,511,627,775.582 and 1,099,511,627,777.153. The deadline is 1,099,511,627,776.

Why does this suffice? The [indexing argument](drafts/cycle_jump.md#counting-minima-from-the-same-coefficients) uses bounds over the entire interval to establish one minimum in each expected window and none in between. The code checks the expansion and the neighboring events. Checking just the last two times would leave open the possibility of a missed event earlier.

## What the general method would change

**Lean checked.** [The longest motion](Spatial.md) under the stated collision rules exists and is unique. This covers all positive masses, including motion with zero angular momentum. Existence alone gives no estimate of the cost of computing a position.

**Research drafts.** The [forecast argument](drafts/fast_forecast.md#statement-and-consequences) asks for a position or an extreme distance to a chosen accuracy on an interval that ends strictly before triple collapse. It allows an encounter between two bodies, even exactly at the requested time. The colliding bodies have positions at contact but their individual Newtonian velocities become singular.

* **A close pair.** The proposed cost bound avoids any dependence on the smallest separation a pair reaches later in the run. For a very tight pair the method can cross many revolutions together. [Counting or indexing events](drafts/compressed_events.md) requires additional margins against a flat minimum, an endpoint or a tie with the chosen cutoff.
* **All three close together.** The bound can still grow as the entire system shrinks. If the initial angular momentum is nonzero, the draft uses its magnitude to give an advance bound. At zero angular momentum, the estimate can depend on how close the bodies actually come to total collapse.
* **A long forecast.** With nonnegative energy and nonzero angular momentum the draft proposes a cost polynomial in the input length, including the number of digits needed to specify the time, and in the requested precision. At negative energy it also charges for elapsed time in energy-dependent units. The [choice of clock](drafts/intrinsic_length.md) and [required input precision](drafts/linear_precision.md) matter separately.

A polynomial estimate can have large constants. The experiments test individual parts of the proposed method. The full adaptive algorithm has yet to be demonstrated on arbitrary inputs.

## When the closest approach could be a collision

Let $`R`$ be the square root of the centered moment of inertia, a measure of the size of the whole system. Let $`m(t)`$ be the smallest $`R`$ reached up to time $`t`$. A collision of two bodies alone leaves $`m(t)`$ positive.

The [closest-approach draft](drafts/closest_record.md) proposes computing $`m(t)`$ and the centered positions multiplied by $`m(t)`$ to a chosen absolute error. Both outputs are set to zero from triple collision onward. They record that the trajectory has ended. If the exact minimum is positive we can divide by it, although doing so magnifies the numerical error.

At nonnegative energy the stronger proposal computes the smallest size over the entire future, when it first occurs and the ordinary positions up to that time. Even a very accurate interval for the minimum may include both zero and small positive values. **Approximating the minimum and deciding whether it equals zero are different tasks.**

## If the initial conditions are uncertain

The [probability argument](drafts/forecast_probability.md#worked-uncertainty-model) draws one starting state and follows it for the whole experiment. Encounters need not be independent.

In one example the masses are 3, 4 and 5. The motion is planar, the energy and angular momentum are zero, and the initial size is uniform between 1 and 2 in normalized units. The starting shape must pass a specified separation test. At that position the allowed velocity direction is sampled uniformly.

Under **that distribution**, the proposed probability of the size ever falling below $`2^{-54}`$ is at most $`2^{-53}`$. The [arithmetic check](../checks/research/verify_flux_budget.py) verifies the constants and inequalities. The probability argument also needs a proof about how a distribution of states moves under gravity. This number says nothing about the odds for one particular measured triple.

## What happens much later?

* [Average velocities](drafts/escape_observables.md) and [a test for a permanent pair](drafts/bound_pair.md) address the long-term outcome. Two bodies can share the same average drift while continuing to orbit each other.
* How does the [choice of launch](drafts/distant_targets.md) change as a destination recedes? At zero energy, the [proposed second threshold](drafts/zero_boundary.md) is $`221/12`$ times either outer mass in the equal-outer-mass example. It concerns a family of launch rules across triangles. The [Euler criterion in Lean](Euler.md) uses $`55/4`$ to decide whether a straight path minimizes action.
* At negative energy, the [escape and return draft](drafts/final_motions.md) distinguishes permanent escape, bounded motion and repeated returns from arbitrarily far away. Two constructions study [hard predictions far from collisions](drafts/fixed_orbit.md) and [records near repeated close triple approaches](drafts/arbitrary_records.md). They encode information in real velocities specified by programs that supply further digits. They leave open what can be decided for a finite list of rational inputs.
