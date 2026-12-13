# How many ways can a triangle collapse?

[Project](../README.md) · [Lean proof](DirectCollapse.md) · [Check the calculations](../checks/README.md#negative-energy) · [Mathematical drafts](drafts/README.md#negative-energy-and-collapse-times)

A **launch** is a set of starting velocities. Fix the masses, the starting triangle and the velocity of its center of mass. A launch produces a **direct collapse** if all three bodies meet at one point without lining up earlier. The triangle can change shape and can even grow at first.

## Two launches with opposite starts

Put masses 17, 26 and 41 at $`(0,0)`$, $`(1,0)`$ and $`(3/5,7/10)`$, with $`G=1/378`$. Fix the energy at $`-35/8`$. The first launch starts by shrinking the triangle’s mass-weighted size. The second starts by increasing it. Both eventually bring all three bodies together.

| Direct launch | Lean proves | Separate calculation |
| --- | --- | --- |
| Starts by shrinking | Arrives before 1.11 | Near 1.10596763579 |
| Starts by expanding | Arrives after 6.145 | Near 6.15243830555 |

[Lean counts both launches and proves there is no third direct one.](../ThreeBody/UnequalLaunch.lean#L62) Even if the bodies line up or [two of them collide first](StartingData.md#which-motions-count), [triple collision is impossible from 1.11 through 6.145](../ThreeBody/UnequalLaunch.lean#L19). The [separate check](../checks/README.md#negative-energy) locates the two arrivals in narrow intervals.

## One triangle, two arrival times

For a closer pair of arrivals, place masses 8, 9 and 10 at $`(0,0,0)`$, $`(1,0,0)`$ and $`(13/20,9/20,3/5)`$. Set the gravitational constant to $`1/27`$ and put the center of mass at rest. All three sides have different lengths.

**At energy −9.575**, the launch that starts by shrinking reaches collapse at about **0.9788860153**. The launch that starts by expanding arrives at about **1.0342265782**.

**At energy −9.579469011004**, both launches start by shrinking. One arrives at about **1.0058520420** and the other at about **1.0058526142**. The difference is less than a millionth of a time unit. To tell these launches apart, it matters *how fast* the triangle shrinks.

**What the calculation checks.** The [example checker](../checks/research/verify_direct_fold.py) uses separate intervals for each time, checks the energy bounds and compares the velocities. The calculations rely on the [mathematical argument for the enclosures](drafts/collapse_action.md). A printed decimal velocity can miss the collision entirely, as the [rounding example](StartingData.md) illustrates.

## A third launch at the same energy

In the 17–26–41 example, consider a different way to aim the bodies. All three sides start to shrink. The energy is still −35/8 and the angular momentum is zero. The [shape changes too slowly](ShapeRate.md#a-launch-that-fails-the-test) for a direct collapse. Lean proves this from the initial velocities alone and [distinguishes that launch from both that work](../ThreeBody/SlowTriangle.lean#L118).

## What Lean establishes for every triangle

At any prescribed positive time [exactly one direct launch](../ThreeBody/PhysicalLaunch.lean#L22) reaches collapse. We can therefore ask what energy that launch has as we vary the time.

* Any [zero or positive energy](../ThreeBody/PhysicalLaunch.lean#L51) gives exactly one direct launch and time.
* The energy curve has a [negative minimum](../ThreeBody/EnergyFloor.lean#L38). It occurs at a finite, positive travel time. [No direct launch has lower energy](../ThreeBody/DirectRange.lean#L59).
* At every energy strictly between that minimum and zero, there are [at least two launches](../ThreeBody/DirectRange.lean#L50). If a trip with the lowest energy takes one hour, for example, one of the two trips takes less than an hour and the other takes longer.
* At any energy, [giving the exact rate of change of squared size as well](../ThreeBody/LaunchReadings.lean#L52) leaves at most one direct launch.

The [minimum changes continuously](../ThreeBody/EnergyFloor.lean#L69) as the starting triangle changes. A small change in the minimum could still change the number of possible launches at a fixed energy. Counting all the launches near the minimum remains harder. There is a range where the starting data alone give the exact answer.

For an [equilateral triangle](RadialLaunches.md#the-entire-count-for-an-equilateral-start), the minimum occurs at relative rest. Exactly one launch works at the minimum, and exactly two work strictly between the minimum and zero. For every other triangle the minimum lies [strictly between](../ThreeBody/StrictSize.lean#L88) the energy at rest and $`-\kappa/R`$, using the notation below.

## Exactly two launches from a size test

The test uses the initial size, masses, gravity and chosen energy. You can apply it without computing either path.

Let $`I`$ be the initial mass-weighted squared distance from the center, summed over all three bodies, and put $`R=\sqrt I`$. At energy $`-H<0`$, compare the initial size with the gravitational scale $`\kappa`$. The ratio is $`x=HR/\kappa`$, where

```math
\kappa=G\sqrt{\frac{(m_1m_2+m_1m_3+m_2m_3)^3}{m_1+m_2+m_3}}.
```

**For a positive ratio at most 0.82, there are exactly two direct launches.** In the 17–26–41 example [the squared ratio](../ThreeBody/UnequalData.lean#L49) is $`34547/78400`$, so the ratio is about 0.664. This is why the test works there.

The [full Lean result](../ThreeBody/TwoNegative.lean#L62) goes slightly farther. It covers $`0<x\le x_*`$, where $`x_*=(1-\cos\theta_*)/2`$ and $`3\sin\theta_*=\theta_*`$ for $`0<\theta_*<\pi`$. For $`0<x<1`$ there are [at least two](../ThreeBody/NegativeLaunch.lean#L55). At $`x=1`$ there is one launch from rest for an equilateral triangle and [at least two launches for every other triangle](../ThreeBody/StrictSize.lean#L94). These counts allow the triangle to change shape and stop counting a route if it passes through a lineup first.

The [proof](TwoLaunches.md) separates possible arrivals into two time windows. One argument rules out a second early launch. Another shows that if two different trips have the same negative energy, the shorter one must satisfy $`2HT^2\le3I`$. That rules out a second late launch.

## When two answers merge into one

**Draft with reproducible examples.** For triangles that pass either of [two geometric tests](drafts/direct_fold.md#the-count-and-two-geometric-tests), the proposed energy curve has a single lowest point. Call that energy $`E_*`$. As the chosen energy drops through this value, the two possible times come together and disappear.

| Chosen energy | Proposed number of direct launches |
| --- | ---: |
| Below $`E_*`$ | 0 |
| Exactly $`E_*`$ | 1 |
| Above $`E_*`$ but below zero | 2 |
| Zero or higher | 1 |

For the 8–9–10 example the calculated minimum lies between **−9.579469011004478425** and **−9.579469011004478418**. The energy −9.579469011004 used in the second example lies just above that interval. An energy measurement whose uncertainty straddles the minimum cannot distinguish zero, one and two answers.

## What changes if the bodies line up first?

A lineup or an earlier two-body collision can create another route to total collapse. The [deadline argument](drafts/prompt_collapse.md) proposes additional tests that exclude such routes for a limited time. Its reference period is

```math
P=\frac{\pi\kappa}{\sqrt{2}\,H^{3/2}}.
```

For the 8–9–10 triangle, the proposed count **by the corresponding deadline** $`P`$ is two at each of the two example energies above, one at the minimum and zero at energy −9.60. At −9.60 there are physically possible starting velocities. The claim concerns whether any of them bring the bodies together by the deadline. The [arithmetic replay](../checks/research/verify_prompt_collapse.py) checks the geometric bounds and comparisons used in this argument.

The [longer-time draft](drafts/negative_atlas.md) studies how more launches might appear as the deadline grows. It proposes a finite description through one period for every noncollinear start and an enumeration at typical starting triangles over all future time. A finite description can include a continuous family of answers. Finding candidates also leaves a separate question of deciding whether a given exact velocity equals one of them.
