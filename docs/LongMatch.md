# Two different mass triples agree through order 23

[The examples](#two-ways-to-explain-the-same-measurements) · [Measurement error](#what-if-the-instrument-has-a-small-error) · [Proof](#how-the-examples-are-certified) · [Reproduction](#check-the-proofs) · [Audit](AuditLongMatch.md)

Two bodies collide. Could one outweigh its partner by more than **100,000 to 1**, or are the two almost equal in mass? Even if you know the total energy and angular momentum, a detailed measurement of the system's overall size can leave both possibilities open.

[Lean proves this happens in two examples](../ThreeBody/SpaceFlyoutCoulombImpactProgBoxExact.lean#L50). In each, exactly two orbits fit the value and first 23 derivatives of size on a clock adapted to the collision. The next derivative tells them apart. A [second theorem](../ThreeBody/SpatialLongMatchExamples.lean#L51) determines how accurate an instrument would have to be to distinguish the two over a short interval.

## Two ways to explain the same measurements

Imagine a graph of the system's moment of inertia about its center of mass. It measures how spread out the bodies are. You can see this one graph, with no view of the individual bodies.

In each example the two explanations have the following [mass ranges](../ThreeBody/SpaceFlyoutCoulombImpactProgBoxRanges.lean#L68).

| What we want to know | First orbit | Second orbit |
| --- | ---: | ---: |
| Heavier colliding mass divided by lighter one | Above 100,000 | Between 1 and 2 |
| Share of total mass in the body outside the collision | Between 0.1% and 50% | Above 99.9% |

Both systems start with three separate bodies. Their first collisions occur on the same date $`\tau`$, and both motions [continue for all time](../ThreeBody/SpaceFlyoutCoulombImpactProgBoxWitness.lean#L52) under the [binary continuation rule](Spatial.md). You can prescribe the common gravity constant $`G>0`$ and any sufficiently short positive time to collision.

At contact the size is one and its ordinary time derivative is zero. The two orbits have **the same negative energy and the same nonzero angular momentum vector** about the center of mass. The [formal statement in terms of ordinary starting positions and velocities](../ThreeBody/SpaceFlyoutCoulombImpactProgBoxExact.lean#L63) spells out one of the pairs.

Ordinary higher derivatives can fail at contact. To compare the graphs, write $`t=\tau+u^3`$ and measure Taylor coefficients at $`u=0`$.

```math
J_n=\left.\frac{1}{n!}\frac{d^n}{du^n}I(\tau+u^3)\right|_{u=0}.
```

For each pair we get three conclusions.

* [Orders 0 through 23 match exactly](../ThreeBody/SpaceFlyoutCoulombImpactProgBoxReading.lean#L74).
* Given the energy and angular momentum magnitude, [exactly two orbits fit through order 23](../ThreeBody/SpaceFlyoutCoulombImpactProgBoxObservation.lean#L65). This counts [orbits up to changes of frame, labels and scale](AngleTest.md#what-counts-as-one-orbit). A separate [upper bound of two](TwoOrbits.md) excludes any third possibility.
* Order 24 differs. With the same conserved quantities given, [each order-24 record identifies just one orbit](../ThreeBody/SpatialLiftCount.lean#L46).

**What this proves in general.** Even with matching energy and angular momentum, a test for equality of the entire size graphs [must reach at least order 24](../ThreeBody/SpatialLongMatchBound.lean#L51) in the worst case. We don’t know whether 24 suffices with those quantities given. When they can differ, [opposite signs of energy can stay hidden through order 25](HiddenEnergy.md).

## What if the instrument has a small error?

Here the observer is choosing **between the two known predictions** in one example. Every size measurement over the whole interval from $`\tau-\delta`$ to $`\tau+\delta`$ can have an unknown absolute error of at most $`\kappa\delta^8`$, with $`\kappa\ge0`$ fixed. The errors need no probability model and can vary with time.

Why the eighth power? [The first difference](../ThreeBody/SpaceFlyoutCoulombImpactProgBoxObservation.lean#L48) occurs at $`u^{24}=(t-\tau)^8`$. Let $`c`$ be its signed coefficient.

```math
c=\lim_{t\to\tau}\frac{I_1(t)-I_2(t)}{(t-\tau)^8}.
```

For every sufficiently short window, the [critical multiplier](../ThreeBody/SpatialLongMatchBoundary.lean#L65) is $`|c|/2`$. The window may have to shrink further as the chosen multiplier approaches that value.

* **Below it**, one reading at the right endpoint suffices. The possible readings for the two orbits do not overlap.
* **Above it**, even the entire measured graph can be identical in the two cases. Take the midpoint of the predicted sizes at every time. It is within the allowed error of both predictions.
* **Exactly at it**, one reading suffices in one example and even the entire graph can be ambiguous in the other.

In the ambiguous case, the best possible worst-case error in estimating the third body's mass fraction is [half the difference between the two fractions](../ThreeBody/SpatialLongMatchWindow.lean#L67). It **exceeds 24.95 percentage points**. To see why, give an estimator the same midpoint graph for both systems. Its one answer must miss at least one true value by half their separation. Always reporting the midpoint of the fractions achieves that bound.

### What decides the boundary?

In the first example body 2 is heavier than body 3 in both systems. In the second example body 3 is heavier in both. Let $`d=J_{26}^{(1)}-J_{26}^{(2)}`$. The entry for each number below is its floor after multiplication by $`10^{15}`$. [Lean encloses the coefficients strictly between successive integers at that scale](../ThreeBody/SpatialLongMatchNext.lean#L83).

| Heavier partner | Scaled floor of $`c`$ | Scaled floor of $`d`$ |
| --- | ---: | ---: |
| Body 2 | −2,099,150 | 627,491 |
| Body 3 | 1,423,664 | 540,155 |

The order-25 term vanishes. The [next correction](../ThreeBody/SpatialLongMatchRemainder.lean#L52) is positive on either side of contact. With $`h=t-\tau`$,

```math
\frac{I_1-I_2}{h^8}=c+d|h|^{2/3}+o(|h|^{2/3}).
```

In the first example $`c<0`$, so the correction decreases the absolute difference relative to $`|c|\,|h|^8`$ and a shared observation remains possible. In the second $`c>0`$ and it increases that difference, so one observation suffices. [The proof treats the two signs separately](../ThreeBody/SpatialLongMatchPhysical.lean#L72). Relabeling a single pair of orbits does not change how well it can be distinguished.

This is a local guarantee for two specific alternatives. It gives no numerical window length and assumes a known collision date. It leaves open the precision needed for reconstruction among arbitrary unknown systems.

## How the examples are certified

1. **Reduce the search to eleven numbers.** The [two collision states](../ThreeBody/SpaceFlyoutCoulombImpactProgBoxPair.lean#L46) share several parameters. The third body's velocity is perpendicular to both the direction of the collision and the line from the pair to that body. All odd orders vanish. There are [four physical equations and seven matching equations](../ThreeBody/SpaceFlyoutCoulombImpactProgBoxMatch.lean#L58) for the even orders from 10 through 22.
2. **Prove an exact solution exists.** A numerical search suggests a center $`x_0`$ and a matrix $`B`$ for each example. For the vector of eleven equations $`F`$, [Lean proves](../ThreeBody/SpaceFlyoutCoulombImpactProgBoxRoot.lean#L55) that the map below sends a small closed ball into itself and contracts distances by a factor of at most one half.

```math
y\longmapsto y-F(x_0+B y).
```

At a fixed point $`F(x_0+B y)=0`$. No assumption that $`B`$ is invertible is needed.

3. **Check the entire enclosure.** [Integer arithmetic in the Lean kernel](../ThreeBody/SpaceFlyoutCoulombImpactProgBoxPositive.lean#L153) checks the center, every column used to bound the contraction, and the coefficient ranges. [The other certificate](../ThreeBody/SpaceFlyoutCoulombImpactProgBoxNegative.lean#L153) uses a different center and matrix. [One joint check](../ThreeBody/SpatialLongMatchNext.lean#L70) ties orders 24 and 26 to the same exact root.
4. **Return to physical motions.** The [realization proof](../ThreeBody/SpaceFlyoutCoulombImpactProgBoxWitness.lean#L88) constructs actual launches. The [orbit count](../ThreeBody/SpatialLiftCount.lean#L52) and [error theorem](../ThreeBody/SpatialLongMatchExamples.lean#L51) now apply to those motions.

## Check the proofs

After [setup](Verification.md), build the combined theorem. The two kernel calculations are the slowest part. Limiting parallel builds can reduce peak memory.

```sh
LEAN_NUM_THREADS=2 lake build \
  ThreeBody.SpatialLongMatchExamples
```

Save the following as `Review.lean` and run `lake env lean Review.lean`. The [axiom audit](AuditLongMatch.md) also covers [eight deliberately damaged inputs](../ThreeBody/SpaceFlyoutCoulombImpactProgBoxControls.lean#L66).

```lean
import
  ThreeBody.SpatialLongMatchExamples
open ThreeBody.Space.Tidal.LongRange
open Impact.ContactSeries
open Program.ProofBox
open Lift
#print Ranges
#print Realization
#print Witness
#print SplitAt
#check twenty_three
#check ambiguity
#check least_orders
open Resolution
#print Within
#print Recover
#print Ambiguous
#print Distinct
#print Blurred
#print Boundary
#check sharp_examples
#print axioms twenty_three
#print axioms ambiguity
#print axioms least_orders
#print axioms sharp_examples
```

For a separate replay including the imported proofs, run

```sh
lake env leanchecker --fresh \
  ThreeBody.SpatialLongMatchExamples
```

The [Python checks](../checks/README.md#two-orbits-through-order-23) independently evaluate integer intervals, compare the two generated Lean sources byte for byte and test incorrect intervals. The proof does not depend on running Python.
