# When does a collision first need a longer record?

[The cutoff](#the-cutoff) · [The interval](#just-above-the-cutoff) · [One million units](#one-million-units) · [How the proof works](#how-the-proof-works) · [Lean](#check-the-proofs)

**Order 16 first becomes insufficient when the heaviest body is about 11.70129 times as heavy as the other two combined.** At the exact boundary, there is only one way to divide the remaining mass that requires order 18. The smaller body gets about 48.61787% of it.

At a binary collision two bodies meet while the third stays separate. We record the [moment of inertia](Twenty.md), a measure of how spread out the three bodies are. Suppose we know all three masses and gravity. The energy, angular momentum and identity of the colliding pair can be unknown. The question is how much of this record guarantees that we can identify the whole motion, up to a change of frame and exchanges of equal masses.

**Order 16** means the first 17 exact coefficients, starting at index zero, in

```math
I(\tau+u^3)=J_0+J_1u+\cdots+J_{16}u^{16}+\cdots.
```

Here $`\tau`$ is the time of collision. If the least order is 18, two motions can agree through 17, but the record through 18 always settles the question. A particular record might identify the motion sooner.

## The cutoff

Call the heaviest mass $`A`$ and the others $`B,C`$. We use two numbers.

| Quantity | Meaning |
| --- | --- |
| $`q=A/(B+C)`$ | How heavy the largest body is compared with the other two combined |
| $`s=\min(B,C)/(B+C)`$ | The smaller body's share of the combined lighter mass |

[Lean proves](../ThreeBody/SpaceRarityOptimal.lean#L38) there is a [unique pair](../ThreeBody/SpaceRarityOptimal.lean#L42) of constants $`D,X`$ with the following properties.

* If $`q<D`$, the answer is 16 for every split.
* If $`q=D`$, the answer is 18 at $`s=X`$ and 16 everywhere else.
* If $`q>D`$, the same split $`s=X`$ continues to give 18. Other splits can also give 18.

The [strict decimal bounds](../ThreeBody/SpaceRarityOptimal.lean#L50) determine 120 places of $`D`$ and 60 of $`X`$. These numbers are truncated. In each line the true value lies strictly between the displayed value and that value plus one in the last place.

```text
D   11.701287937831214683541409849359812353545032947488639484239033338606949398292617144982032848540421894427060622554107284193
X   0.486178721525869792013902539509145792410650450187419814895824
```

[Both constants are irrational](CriticalAlgebra.md). Their algebraic degrees are 401 for the heavy ratio and 802 for the share. Neither admits a formula built from rational numbers by arithmetic and roots. The [joint theorem](../ThreeBody/SpatialCriticalThreshold.lean#L58) takes no numerical estimate as an assumption.

## Just above the cutoff

Suppose

```math
D < q\le\frac{11}{0.94006}=11.70138076293\ldots
```

[Exactly one closed interval](../ThreeBody/SpatialMassBandRule.lean#L30) of splits requires order 18. Call its endpoints $`L(q)`$ and $`U(q)`$. The interval contains $`X`$ in its interior and lies strictly between 48% and 49%.

| Smaller share | Least order |
| --- | ---: |
| $`s<L(q)`$ | 16 |
| $`L(q)\le s\le U(q)`$ | 18 |
| $`s>U(q)`$ | 16 |

These are the [only two splits](../ThreeBody/SpatialMassBandOrder.lean#L54) where the first threshold $`d(s)`$ from the [full mass diagram](Thresholds.md#all-positive-masses) equals $`q`$. Both endpoints move [strictly outward](../ThreeBody/SpatialMassBandWindow.lean#L34) as $`q`$ increases. [The width](../ThreeBody/SpatialMassBandBounds.lean#L35) satisfies

```math
11\bigl(U(q)-L(q)\bigr)^2\le 2(q-D).
```

For any increase $`\Delta q`$ within this range, [neither endpoint can move by more than](../ThreeBody/SpatialMassBandBounds.lean#L42) $`\sqrt{2\Delta q/11}`$. This proves continuity, including at $`D`$ if we set both endpoints equal to $`X`$ there. The inequality gives an upper bound on the width. It does not give its exact growth rate.

The upper limit above comes from the region covered by the proof. We do not know from this argument how far the single interval persists. For larger ratios the [general test](MassTest.md) still applies, including [the choices requiring 19 or 20](LightSplit.md).

## One million units

Divide a million units between the two lighter bodies in positive integers. There are 500,000 ways to do it when the smaller body is listed first. Vary the heaviest mass.

| Heaviest mass | Smaller mass requiring 18 | Number of splits |
| ---: | ---: | ---: |
| 11,701,288 | 486,176 through 486,181 | 6 |
| 11,701,300 | 486,140 through 486,217 | 78 |
| 11,701,380 | 486,072 through 486,285 | 214 |

For the first row, the two splits just outside the interval have smaller masses 486,175 and 486,182. Each requires 16. Moving one unit inward at either end changes the answer to 18. The interval theorem settles the points between and beyond those four.

[Lean proves all three counts](MillionSplits.md) from [twelve rational certificates](MillionSplits.md#what-lean-verifies). A separate [interval calculation](../checks/research/impact_band.py) locates the two edges in each example. The [Lean calculator](MassTest.md#try-the-calculator) gives the same orders at all twelve points. The [automatic search](GridSearch.md) also covers other totals up to 10 to the 60th power.

## How the proof works

1. **Find the earliest possible ambiguity.** For each split, [a pair of indistinguishable motions exists through order 17](Thresholds.md#why-the-first-transition-happens-only-once) once $`q`$ reaches a threshold. The first possible failure across all splits is the smallest of these thresholds. It corresponds to the largest possible $`r=11/q`$.
2. **Exclude distant candidates.** A candidate needs to satisfy a position equation and a constraint that allows real velocities. For $`r\ge0.94006`$, [a finite cover](../ThreeBody/SpaceRarityOptRegion.lean#L15) confines every candidate to a small rectangle in two auxiliary coordinates. [Five rational numbers](../ThreeBody/SpaceRarityOptPoint.lean#L14) give a feasible lower bound on the maximum and a [separate upper bound](../ThreeBody/SpaceRarityOptDistance.lean#L43). Lean evaluates the necessary inequalities exactly.
3. **Rule out two winners.** Two distinct points at the maximum would yield a [strictly better point between them](../ThreeBody/SpaceRarityOptMidpoint.lean#L25). The argument uses explicit [bounds on the curvature](../ThreeBody/SpaceRarityOptBend.lean#L49) of the polynomials that express the physical constraints.
4. **Rule out holes.** At any fixed level in this range, take two splits that allow ambiguity. [Choosing a suitable weighted average](../ThreeBody/SpatialMassBandInterior.lean#L44) gives a strict improvement at every intermediate split. The [quantitative gain](../ThreeBody/SpatialMassBandStrict.lean#L26) bounds the separation of the candidate points, which [bounds the movement of the two endpoints](../ThreeBody/SpatialMassBandMotion.lean#L23).

A [separate calculation](../checks/research/impact_optimum.py) checks the same digits with a different system of equations. It uses the original squared speed constraint and a condition for a stationary point. It verifies one root inside a small box and excludes six shifted boxes. That local calculation alone would leave open the possibility of a better point elsewhere. The global proof rules it out.

## Check the proofs

Save this as `Review.lean` in the [configured repository](Verification.md).

```lean
import ThreeBody.SpatialMassBandRule
open ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity

#print Optimal
#check optimum
#check Optimal.unique
#check Optimal.bounds
#print Opt.digits
#print Opt.ratioDigits
#print Opt.fractionDigits
#print MassBand.cap
#print MassBand.floorLevel
#print MassBand.Diagram
#check MassBand.diagram
#check MassBand.Window.unique
#check MassBand.Window.level
#check MassBand.Window.physical
#check MassBand.Window.grows
#check MassBand.Window.width
#check MassBand.Window.motion

#print axioms optimum
#print axioms Optimal.bounds
#print axioms MassBand.diagram
#print axioms MassBand.Window.level
#print axioms MassBand.Window.motion
```

```sh
lake build ThreeBody.SpatialMassBandRule
lake env lean Review.lean
lake env leanchecker --fresh ThreeBody.SpatialMassBandRule
python3 -B checks/research/impact_optimum.py
lake build ThreeBody.SpatialMassInputsExamples
python3 -B checks/research/impact_band.py --run
```

[All declarations](AuditCriticalMass.md) · [Full mass diagram](Thresholds.md) · [Independent checks](../checks/README.md#checking-the-critical-mass-ratio) · [Proof index](ProofIndex.md)
