# How six splits become seventy-eight

[All three examples](#all-three-examples) · [Why four checks suffice](#why-four-checks-suffice) · [What Lean verifies](#what-lean-verifies) · [Run the checks](#run-the-checks)

Divide one million units of mass between two bodies. Give a third body 11,701,288 units. Of the 500,000 possible splits, just **six** need a longer record to identify the motion at a collision. Add 12 units to the heavy body and that count rises to **78**.

We know all three masses and gravity. Two bodies collide while the third stays separate. We observe how spread out the system is. [Order 16](Twenty.md#how-much-do-we-have-to-measure) means knowing 17 exact coefficients of the moment of inertia at the collision, starting with the value there. If two different motions can agree through order 17, yet 18 always identifies the motion, the least sufficient order is 18. The test concerns how much information is sufficient for **every** such collision at these masses. It does not predict which initial conditions will lead to a collision.

## All three examples

Let $`j`$ be the smaller lighter mass, in whole units. The other has $`1{,}000{,}000-j`$ units. Count each split once, so $`1\le j\le500{,}000`$. All three examples use the same range.

| Heaviest mass | Order 18 exactly when | Count |
| ---: | --- | ---: |
| 11,701,288 | [486,176 through 486,181](../ThreeBody/SpatialMassProbeMillion.lean#L17) | 6 |
| 11,701,300 | [486,140 through 486,217](../ThreeBody/SpatialMassProbeMillion.lean#L29) | 78 |
| 11,701,380 | [486,072 through 486,285](../ThreeBody/SpatialMassProbeMillion.lean#L41) | 214 |

**Every other split requires 16.** [Lean checks both directions](../ThreeBody/SpatialMassProbePhysical.lean#L49) and [all three counts](../ThreeBody/SpatialMassProbeMillion.lean#L54). The result holds for any positive gravity and any common mass unit. The first example gives six distinct mass lists, each of which needs order 18 in the worst case. It says nothing about how frequently such collisions occur. The [exact threshold](CriticalAlgebra.md) cannot be reached with whole masses.

## Why four checks suffice

At these heavy masses, the [interval theorem](CriticalMass.md#just-above-the-cutoff) puts all splits needing 18 in one interval. For the first example the proof tests just four points.

| Smaller mass | Other lighter mass | Least order |
| ---: | ---: | ---: |
| 486,175 | 513,825 | 16 |
| 486,176 | 513,824 | 18 |
| 486,181 | 513,819 | 18 |
| 486,182 | 513,818 | 16 |

The middle two points belong to the interval, so every integer between them belongs too. The two outside points exclude every remaining possibility. The same [four-point argument](../ThreeBody/SpatialMassProbeFence.lean#L35) works for the other rows. Lean also [proves that every counted split gives actual positive masses](../ThreeBody/SpatialMassProbeCount.lean#L28).

The proof above starts with proposed boundaries. To find them from the masses, use the [Lean search](GridSearch.md). At this scale 34 tests suffice. A separate [Python calculation](../checks/research/impact_band.py) locates the same boundaries.

## What Lean verifies

For each point, the test asks whether two physically possible motions can still agree at order 17. Fixing the split fixes one ratio $`k`$. That restricts the two coordinates in the [polynomial test](CriticalMass.md#how-the-proof-works) to a line $`d=kt`$.

* **Inside.** At a rational trial point Lean checks [three strict inequalities](../ThreeBody/SpatialMassProbeTest.lean#L38). They imply that two motions can agree even at a slightly smaller heavy ratio. At the specified ratio, order 18 is necessary and sufficient.
* **Outside.** A candidate must make a weighted sum of the constraints nonnegative. [A quadratic upper bound](../ThreeBody/SpatialMassProbeSupport.lean#L23) rules this out along the entire admissible part of the line. If the bound is $`H+Vx-Cx^2`$ with $`C>0`$, [one strict inequality](../ThreeBody/SpatialMassProbeSupport.lean#L31) is enough.

```math
4CH+V^2<0.
```

[The first four certificates](../ThreeBody/SpatialMassProbeSix.lean), [the next four](../ThreeBody/SpatialMassProbeSecond.lean) and [the last four](../ThreeBody/SpatialMassProbeThird.lean) use rational numbers with denominator $`10^{30}`$. A [decimal search](../checks/research/impact_band_points.py) produced these trial numbers. Lean checks the rational comparisons directly and proves their consequences for real masses. The proof makes no assumption about how the trial points were chosen.

## Run the checks

Save this as `Review.lean` in the [configured repository](Verification.md).

```lean
import ThreeBody.SpatialMassProbeMillion
open ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.MassProbe

#print Fence
#print Possible
#print choices
#check impossible
#check box.input
#check yes.interior
#check no.exterior
#check build
#check Fence.all_masses
#check Fence.splits
#check Fence.count
#check marks6
#check marks78
#check marks214
#check million

#print axioms marks6
#print axioms marks78
#print axioms marks214
#print axioms Fence.all_masses
#print axioms million
```

```sh
lake build ThreeBody.SpatialMassProbeMillion
lake env lean Review.lean
lake env leanchecker --fresh ThreeBody.SpatialMassProbeMillion
```

To regenerate the candidate numerators and check all twelve points with the [general mass calculator](MassTest.md), run

```sh
python3 -B checks/research/impact_band_points.py
lake build ThreeBody.SpatialMassInputsExamples
python3 -B checks/research/impact_band.py --run
```

[All declarations](AuditMillionSplits.md) · [Critical ratio](CriticalMass.md) · [Full mass diagram](Thresholds.md) · [Proof index](ProofIndex.md)
