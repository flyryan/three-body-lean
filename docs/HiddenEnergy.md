# The sign of the energy can stay hidden through order 25

[Examples](#two-experiments) · [Measurement accuracy](#how-accurate-must-the-instrument-be) · [General result](#what-applies-to-other-motions) · [Lean](#check-the-proofs)

Imagine watching three gravitating bodies through an instrument that reports just one number, their **size**. Each body contributes its mass times the square of its distance from the center of mass. The instrument adds those three contributions. A graph of that number over time can reveal a surprising amount about the motion.

Can it tell us whether the system has positive or negative energy? Here we know the gravitational constant, the time of the first collision and which two bodies met. We have no separate measurements of the masses, energy or angular momentum.

**Two systems with opposite signs of energy give exactly the same first 26 numbers.** The numbers are the size at the collision and the next 25 Taylor coefficients in a clock in which physical time slows down at the collision. [Lean rules out every decision rule based on those data](../ThreeBody/SpaceFlyoutCoulombImpactProgBoxFreeRule.lean#L58). Even unlimited computation cannot recover information these measurements leave out.

Energy means kinetic energy in the center of mass frame plus gravitational potential energy. The sign has consequences for what the system can do. For example, if all three distances grow without bound, potential energy tends to zero, so total energy must be nonnegative. With negative energy one body can still escape while the other two remain together.

## Two experiments

In each experiment both systems start with three separate bodies. Bodies 2 and 3 meet first, at the same time $`\tau`$ in both systems. At that instant their size $`I`$ equals one and its ordinary time derivative is zero. We compare the Taylor coefficients of $`I(\tau+u^3)`$ at $`u=0`$. [Why use this clock?](AllOrders.md)

| What Lean checks | First system | Second system |
| --- | ---: | ---: |
| [Energy in the opposite-sign example](../ThreeBody/SpaceFlyoutCoulombImpactProgBoxFreeExact.lean#L65) | −0.104521 to −0.104520 | 0.002195 to 0.002196 |
| [Energy with more even masses](../ThreeBody/SpaceFlyoutCoulombImpactProgBoxFreeExact.lean#L98) | −0.690903 to −0.690902 | −0.532378 to −0.532377 |

All bounds are strict. In the first experiment the body outside the collision accounts for less than 0.001% of the total mass in one system and more than 10% in the other. In the second experiment **every** body carries between 10% and 77% of its system's mass. Here even knowing that the energy is negative leaves room for a large error in its value.

The [mass fractions](../ThreeBody/SpaceFlyoutCoulombImpactProgBoxFreeDomain.lean#L57) distinguish the systems in either experiment. The largest fraction exceeds three quarters in the first system and stays below two thirds in the second. Relabeling and uniformly scaling the masses preserve those fractions.

In both experiments the motions continue for all time under the [binary continuation rule](Spatial.md). Both angular momenta are nonzero, with the first larger in magnitude. The examples work for any prescribed $`G>0`$ and every sufficiently short time from launch to collision.

**Orders 0 through 25 agree exactly. Order 26 separates these two alternatives.** We have [a finite bound](AllOrders.md) on the number of coefficients needed to decide whether two entire size graphs agree. [Its least possible order is at least 26](../ThreeBody/SpatialHiddenEnergyBound.lean#L56). We don't know whether 26 suffices or how many other orbits fit these particular readings. When the energy and angular momentum are supplied, [a different construction](LongMatch.md) gives a tie through order 23.

## How accurate must the instrument be?

Now suppose we know the two candidate motions in one row of the table. We want to tell them apart from noisy measurements of size over a short interval centered at the collision. We can watch continuously. Every reading can have an error of either sign.

Write $`h=t-\tau`$. On both sides of the collision the difference has the form

```math
\begin{aligned}\Delta I &= c|h|^{26/3}+d|h|^{28/3}\\ &\quad+o(|h|^{28/3}).\end{aligned}
```

The last term becomes negligible compared with the second term. [Lean bounds both coefficients](../ThreeBody/SpatialHiddenEnergyExamples.lean#L68). Each entry below is the integer immediately below the scaled coefficient. For instance, the first value of $`10^{15}c`$ lies strictly between −1,288,718 and −1,288,717.

| Scaled term | Opposite signs | More even masses |
| --- | ---: | ---: |
| $`10^{15}c`$ | −1,288,718 | 173,867,261,744 |
| $`10^{15}d`$ | −797,455 | −41,725,103 |

Let $`\delta`$ be the time from the center to either end of the interval. Suppose every error is at most $`\kappa\delta^{26/3}`$ in absolute value, for a fixed $`\kappa\ge 0`$. For all sufficiently small $`\delta>0`$ we get the following [sharp threshold](../ThreeBody/SpatialHiddenEnergyExamples.lean#L56).

* **Below half the leading gap** ($`\kappa<|c|/2`$), one reading at the right endpoint distinguishes the two.
* **Above it**, the midpoint of the two predicted graphs could be the observed graph for either motion. Even watching continuously, [any energy estimate can miss by more than 0.05](../ThreeBody/SpatialHiddenEnergyExamples.lean#L96) on one of them.
* **At equality**, the sign of the correction matters. In the first experiment it widens the gap and the endpoint works. In the second it narrows the gap and a shared observation is possible.

The factor of two comes from the two error allowances. The first prediction can be measured a little too high and the other a little too low. The proof gives no numerical cutoff for how small the window must be.

## What applies to other motions?

[One finite order bounds all the exponents](../ThreeBody/SpatialHiddenEnergyUniform.lean#L90). Take any two motions whose size graphs differ but whose sizes agree at the time of interest. This can be an ordinary time or a binary collision. Let $`n`$ be the first order where their Taylor coefficients in the slowed clock differ and $`c`$ the difference. The absolute gap divided by $`|h|^{n/3}`$ tends to $`|c|`$. The same strict tests above and below $`|c|/2`$ work for errors on that scale. The constant and the usable window depend on the pair. The first difference alone need not settle equality.

There is also [an exact test for estimation](../ThreeBody/SpatialHiddenEnergyEstimate.lean#L79) with any family of predictions, even an infinite one. Pick what you want to estimate, such as total energy. Allow each observation time its own error bound. A method achieving absolute error at most $`\varepsilon`$ exists precisely when the following test passes.

> For every pair of predictions that stay within twice the instrument error of each other at every observation time, the two target values differ by at most $`2\varepsilon`$.

For a [yes or no question](../ThreeBody/SpatialHiddenEnergyEstimate.lean#L105), every pair that gives different answers must be farther apart than twice the allowed error at some observation time. These tests describe what the data can determine. Finding all the candidates and implementing the decision can still be difficult.

If the family is finite and each reading has the same error allowance, [two or three readings suffice](ThreeChoices.md) for every decision possible on a sufficiently short window.

## How the examples are certified

The [twelve equations](../ThreeBody/SpaceFlyoutCoulombImpactProgBoxFreeMatch.lean#L63) impose four physical constraints and match the eight even coefficients from 10 through 24. The choice of variables makes the earlier coefficients agree and the odd coefficients vanish. We let the conserved quantities vary across the two systems.

For each example Lean checks a [small box containing a solution](../ThreeBody/SpaceFlyoutCoulombImpactProgBoxFreeDigits.lean#L77) using the [contraction argument](LongMatch.md#how-the-examples-are-certified). The [first](../ThreeBody/SpaceFlyoutCoulombImpactProgBoxFreeOpposite.lean#L177) and [second](../ThreeBody/SpaceFlyoutCoulombImpactProgBoxFreeComparable.lean#L177) certificates each check all twelve derivative columns. The [order 28 check](../ThreeBody/SpatialHiddenEnergyNext.lean#L69) uses the same boxes. [Eight deliberate changes](../ThreeBody/SpaceFlyoutCoulombImpactProgBoxFreeControls.lean#L68) test the width, center, a reversed column and an incorrect interval for the first gap.

## Check the proofs

After [setup](Verification.md), run the following from the repository root. The last command replays the imported proofs as well. [Optional Python checks](../checks/README.md#opposite-energy-signs) regenerate the proposed boxes. The [axiom report](AuditHiddenEnergy.md) lists the checked declarations.

```sh
LEAN_NUM_THREADS=2 lake build \
  ThreeBody.SpatialHiddenEnergyExamples
lake env lean Review.lean
lake env leanchecker --fresh \
  ThreeBody.SpatialHiddenEnergyExamples
```

Save this as `Review.lean` before running the second command.

```lean
import
  ThreeBody.SpatialHiddenEnergyExamples
open ThreeBody.Space.Tidal.LongRange
open Impact.ContactSeries
open Program.ProofBox.Free
#print SignTest
#check no_sign_test
#check opposite_energy
#check moderate_masses
open Lift
#check Hidden.least_orders
#print Hidden.Experiment
#check Hidden.examples
#check Hidden.Experiment.obstruction
open Measurement
#print Guarantee
#check minimax
#check decide_iff
#print Threshold
#print Critical
#check all_pairs
#print axioms no_sign_test
#print axioms Hidden.examples
#print axioms Hidden.least_orders
#print axioms minimax
#print axioms all_pairs
```
