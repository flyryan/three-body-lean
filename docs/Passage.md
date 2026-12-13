# Following all three bodies through a two-body collision

[Physical theorem](../ThreeBody/SpaceLocalCartesian.lean#L66) · [Crossing theorem](../ThreeBody/SpaceLocalCrossing.lean#L62) · [Proof index](AuditPassage.md) · [Run the six tests](../checks/README.md#following-the-bodies-after-contact)

Two bodies begin so close together that their separation is smaller than $`10^{-20}`$ in the units of these examples. At time zero they meet. By $`10^{-4}`$ units of time on the other side, the distance between them has grown to a few thousandths. Can one calculation follow all three bodies across that whole change of scale?

**All six tests passed.** We tested each choice of pair in both directions of time. At the instant of contact, the two position estimates agree with the same point to within $`10^{-26}`$. The last four queries put all three bodies apart. These are tests of position. The ordinary velocity of a body in the colliding pair [has no finite value at contact](../ThreeBody/SpatialContactLaw.lean#L29).

## What the solver knows

The [test cases](Impact.md#six-starting-points) have masses 1, 2 and 5. We construct the inputs from a known collision. That gives us both an exact time to ask for and the exact answer at that instant. At the starting point we record the positions and velocities of the three bodies while they are apart. The inputs describe exact real numbers that can supply more digits when needed. Rounding them first could turn a collision into a near miss.

[The calculation](../ThreeBody/SpaceLocalCartesian.lean#L27) takes the masses, gravity constant, positions, velocities, precision and a signed list of steps. It picks its own coordinates. It gets neither the label of the colliding pair nor the time of impact. We use the known time **when we ask for positions**. How to recognize an unknown collision from approximate observations remains a separate question.

For each start we ask for six sets of positions on the same computed path.

* Halfway to contact in physical time.
* Exactly at contact.
* At distances of $`10^{-6}`$, $`10^{-5}`$, $`5\times10^{-5}`$ and $`10^{-4}`$ in physical time beyond contact, in the direction of travel.

| Pair | Energy | Initial distance | Distance at the last query |
| --- | ---: | ---: | ---: |
| 1 and 2 | −2 | 3.64 × 10⁻²² | 0.00458377468 |
| 2 and 3 | 0 | 2.47 × 10⁻²¹ | 0.00275212140 |
| 3 and 1 | 3 | 7.90 × 10⁻²² | 0.00395359321 |

The distances are rounded. Both directions agree at the precision shown.

## Why the solver can take longer steps

Ordinary gravity divides by distance squared. We use [coordinates and a clock that stay regular at contact](Spatial.md). For one step, approximate every component by a polynomial. Give it a margin for error that grows as the step proceeds. With $`x`$ running from zero to one along the step, the margins in these examples are proportional to $`(1+x)^8`$.

1. [Check the starting point](../ThreeBody/SpaceLocalCell.lean#L49). Each margin must contain all the uncertainty inherited from the previous step.
2. [Check the rate of change](../ThreeBody/SpaceLocalStep.lean#L55). Insert the entire range of allowed states into the equations. Bound the difference between the resulting rates and the slopes of the polynomials.
3. [Prove the path stays inside](../ThreeBody/SpaceLocalTube.lean#L59). If a component were the first to reach the edge, the margin would be growing too fast for it to get there. This gives a bound at [every point of the step](../ThreeBody/SpaceLocalStep.lean#L69). Pass the ending uncertainty to the next step.

The proposed polynomial may be poor. [The check can reject it](../ThreeBody/SpaceLocalGuess.lean#L79), and the theorem only uses accepted steps. We use one short step with 24 coefficient vectors and five longer ones with 40 each. That totals **224 vectors per path**, each with 26 components. This count excludes preparing the inputs, testing the margins and locating the requested times. It is a measure of series length, not a runtime guarantee.

## How to read the result

[Lean checks the chain of steps](../ThreeBody/SpaceLocalTrace.lean#L57), [where the physical clock reaches a requested time](../ThreeBody/SpaceLocalClock.lean#L83) and [the error in each returned position](../ThreeBody/SpaceLocalCartesian.lean#L66). The clock can slow to a standstill at contact. The proof uses values on either side of the requested reading, so it never needs to divide by the speed of the clock there.

[The crossing theorem](../ThreeBody/SpaceLocalCrossing.lean#L62) applies to these constructed examples when the steps and queries succeed and the final separation test passes. It puts the start and end on opposite sides of an actual collision. All three bodies are apart at the two ends. It does not count every possible encounter between the queried times.

**Numerical check.** A [separate calculation](../checks/series/defects.py) starts directly at the known contact. It takes different steps, bounds the error left after inserting its polynomials into the equations and checks the positions in physical time. The [comparison](../checks/series/passage.py) covers 36 queries and 324 coordinates. The largest bounds on the distance between a body’s answer and the reference were below $`6.56\times10^{-37}`$ for the first two queries and $`2.62\times10^{-21}`$ for the last four. The requested limits were $`10^{-26}`$ and $`10^{-12}`$, respectively. This test exercises the program and its printed output. Lean proves the general implication from successful checks to correct answers.
