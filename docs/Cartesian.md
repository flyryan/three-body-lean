# Positions from the original starting data

[Project](../README.md) · [Try the program](../checks/README.md#forecasting-from-positions-and-velocities) · [Proof index](ProofIndex.md#37-from-masses-positions-and-velocities) · [All audited steps](AuditCartesian.md)

Give the program the masses, the strength of gravity, three starting positions and three starting velocities. Pick a time, forward or backward, and tell it how much position error you will accept. It returns **three positions in the original frame**, each given by three fractions. You do not need to know in advance whether a pair will collide.

[Lean verifies the program](../ThreeBody/SpatialInputProgram.lean#L59) for Newtonian point masses in three dimensions, with positive masses and gravity and three distinct starting positions. We use [explicit rules](Spatial.md) for continuing through a two-body collision. The guarantee includes the instant of contact.

For several times at once, the [shared table program](Reuse.md#running-a-smaller-table) uses the same starting data. It lets you set the amount of series work and reports which times it could certify.

## When will it finish?

**If the total angular momentum about the center of mass is nonzero**, the three bodies can never all meet. The [exact test](../ThreeBody/SpatialSpinCriterion.lean#L46) checks this condition on the input fractions. The [automatic program](../ThreeBody/SpatialSpinTest.lean#L38) is then guaranteed to return positions for any requested time and positive tolerance.

**If the angular momentum is zero**, the motion could end when all three meet. The [quadratic test](Safety.md) can rule out a triple meeting up to the requested time. At zero or positive energy the [speed and time tests](Future.md) can go further. Use [`inspect`](../checks/README.md#testing-the-whole-future) to check the input alone. Use `forecast` to compute positions only when a test guarantees an answer. Use `future` to test whether the motion continues for all future times.

The [program with a level limit](../ThreeBody/SpatialLimited.lean#L16) lets you try a finite search. [All sufficiently high levels succeed](../ThreeBody/SpatialLimited.lean#L38) for any time inside the motion. No level can give a successful answer outside that interval. A failed attempt at one level cannot tell you which case you are in.

These guarantees concern eventual success. One series can need an enormous number of coefficients, even if the bodies remain well apart. Start with the level limit when trying unfamiliar data. That option is available at any angular momentum.

## The seven-pass input

Take [these three masses, positions and velocities](../ThreeBody/SpatialSevenProgram.lean#L17). At time 12 the [automatic program is guaranteed to return positions](../ThreeBody/SpatialSevenProgram.lean#L64) within one millionth of a distance unit for each body. The `0` at the end of the Lean expression is the fallback limit for zero angular momentum. These data have [nonzero angular momentum](../ThreeBody/SpatialSevenProgram.lean#L46), so the program ignores that limit.

The [more general proof](../ThreeBody/SpatialSevenProgram.lean#L52) allows any nonzero rational multiplier on all three starting velocities, any rational time and any positive rational tolerance. Changing the velocities can change the number of close passes. Neither conclusion depends on that count.

We ran [a separate Newtonian check](Twelve.md) all the way to time 12. It confirms the final positions and velocities. The automatic series calculation has so far been tested on shorter times. The [budget for a different search](Plan.md#what-happens-on-the-seven-pass-input) illustrates the scale of the difficulty.

## What changed between input and output?

1. **Choose coordinates.** A pair of points defines an arrow between them. The program needs a four-number representation of the arrow that stays useful when its length goes to zero. There are two formulas. At least one works for every nonzero arrow. [Lean checks the selection](../ThreeBody/SpatialSamples.lean#L31) even when a component is exactly zero. The test looks for a strictly positive denominator.
2. **Prepare the series.** Compute [the energy](../ThreeBody/SpatialEnergyInput.lean#L38), momenta and scale of the initial state. [Lean proves](../ThreeBody/SpatialStageInput.lean#L59) that the 26 starting numbers describe the original data. [Integer square roots](../ThreeBody/SpatialRadical.lean#L58) and [division by positive numbers](../ThreeBody/SpatialReciprocal.lean#L53) allow irrational intermediate values.
3. **Find the time.** The [integer interval program](Dyadic.md) calculates as many series coefficients as it needs. It uses two readings of the clock to bracket the target and bound the error in the positions relative to the center of mass.
4. **Put the whole system back in motion.** Its center moves at a constant velocity. Half the error budget goes to the relative positions. The other half covers [the translation](../ThreeBody/SpatialAbsolute.lean#L56). The [combined bound](../ThreeBody/SpatialCartesian.lean#L43) uses ordinary Euclidean distance for each body.

A second interface works with [computable real inputs](../ThreeBody/SpatialFullReturn.lean#L18). For example, a routine can supply a fraction within $`2^{-k}`$ of an input whenever asked for $`k`$ bits. [Lean checks the conversion](../ThreeBody/SpatialCauchy.lean#L38). To use the unlimited program in this setting, one can supply a [proof of nonzero angular momentum](../ThreeBody/SpatialFullReturn.lean#L44). Deciding whether an arbitrary real number represented by approximations is exactly zero remains a separate issue.

## What we ran

Each run asked for positions at $`-10^{-11},0,10^{-11}`$ with error below $`10^{-26}`$ per body. We chose short times so that a second calculation could check the answers directly in physical coordinates. Every nonzero-time query resolves the effect of gravity. Continuing along the starting velocities alone misses the requested accuracy.

| Starting conditions | Angular momentum | Terms for each of the three times |
| --- | --- | ---: |
| [Seven-pass input](Seven.md), masses 3, 4 and 5 | Nonzero | 16 |
| Moving center of mass, one edge on the vertical axis, masses 1, 3 and 5 | Nonzero | 32 |
| Contracting triangle, masses 2, 3 and 7 | Zero | 32 |
| Three points on the vertical axis, masses 1, 2 and 3 | Zero | 32 |

The [level-limited and automatic runs](../checks/README.md#forecasting-from-positions-and-velocities) returned identical fractions in all twelve cases. A run limited to the first eight terms returned no answer on all twelve. This experiment does not follow the seven-pass system out to time 12. The [budget at time 12](Plan.md#what-happens-on-the-seven-pass-input) comes from a different theorem.

## How we checked the answers independently

The [separate calculation](../checks/series/cartesian.py) uses the initial Newtonian accelerations in the original coordinates. It never needs the regularized series or its clock.

Take a lower bound $`d>0`$ on the initial pair distances, an upper bound $`V`$ on the initial speeds and total mass $`M`$. Up to a first time when any distance falls to $`d/2`$, acceleration is bounded by $`A=4GM/d^2`$. For $`s=|T|`$, the check verifies

```math
2Vs+As^2 < d/2.
```

The left side bounds how much any pair can close. That rules out such a first time. Speeds are at most $`V+As`$. The derivative of $`r/\|r\|^3`$ has operator norm at most $`4/\|r\|^3`$. Using the bound on relative speed, the rate of change of acceleration is therefore at most $`J=64GM(V+As)/d^3`$.

For each body we compare the result with

```math
q(0)+T v(0)+\tfrac12 T^2 a(0)
```

and allow $`Js^3/6`$ for the remaining terms. All 36 position vectors passed even after adding that allowance to the discrepancy. The comparison uses 384-bit interval arithmetic. It is a separate check of the executable. The proof of the position guarantee is in Lean.

## What the proof covers

The formal statements start with numbers of the specified types and finish with exact fractions. The text parser, file handling, Lean compiler, hardware and Python comparison are outside the proof. The tests check that the executable behaves as expected on these inputs. They establish no general practical runtime or rule for continuing a triple collision.
