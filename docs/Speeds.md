# Why a steady escape can have three changing speeds

[Burrau’s triangle](../Orbits.lean#L47) · [The 36–77–85 triangle](../Orbits.lean#L58) · [General theorem](../ThreeBody/SpatialPassageClassification.lean#L45) · [Proof index](AuditSpeeds.md)

Start three masses at rest at the corners of either right triangle below. The lightest body A escapes. B and C orbit each other. As time goes on, the velocity of A relative to the **center of mass** of B and C settles down.

Now put an observer on B. As B swings around C, its own motion changes how fast A appears to move. An observer on C experiences a similar effect. **All three relative speeds keep changing forever.** Lean gives numerical bounds on how much they change.

[The seven types of final motion](FinalMotion.md) use distance growth. A distance can grow at least linearly even while its rate of change oscillates.

## Two checked examples

A relative speed here means the magnitude of the difference between two velocity vectors. All quantities use the units of the [initial data](RightTriangle.md#the-starting-data), with the gravitational constant equal to one.

| Masses and opposite side lengths | All three speeds are below | All three speeds are above | Every speed takes every value in |
| --- | ---: | ---: | ---: |
| [3, 4, 5](../Orbits.lean#L52) | 4 | 19 | [4, 19] |
| [36, 77, 85](../Orbits.lean#L62) | 5 | 50 | [5, 50] |

Let T be the time it takes the limiting pair to complete one orbit. Each row applies to **every interval of length T after some time**. There is an instant when all three speeds are below the low mark, and another instant when all are above the high mark. They can cross an intermediate value at different times. The bounds leave room for a wider range.

This holds for the exact launches and for independent changes to all nine position coordinates and all nine velocity coordinates. Each change can be as large as $`2^{-1200}`$ in [the first box](Burrau.md#what-changes-if-the-launch-is-imperfect) and $`2^{-152}`$ in [the second](RightTriangle.md#what-is-proved). The period can vary with the launch. The proof gives no numerical deadline for the first interval with this guarantee.

Both examples are ordinary Newtonian motions for **all real time**. Every pair stays at least 1/2500 apart in the first family and 1/1000 apart in the second. All three speeds stay bounded at late times. The observed variation persists even with this protection against collisions.

## Three measurements

Write $`r=A-B`$ for the displacement from B to A at time $`t`$.

| Measurement | Meaning | In both families |
| --- | --- | --- |
| $`\lVert r\rVert/t`$ | Distance divided by time since launch | Approaches a positive constant, the same for A relative to C |
| $`\lVert\dot r\rVert`$ | Instantaneous relative speed, including sideways motion | Repeatedly crosses the interval in the table |
| $`d\lVert r\rVert/dt`$ | Rate of increase of the distance | The component of relative velocity along the line of sight |

The [formal definition](../ThreeBody/SpatialPassageSides.lean#L32) takes the derivative of the vector before taking its norm. Changing the orientation of the vector preserves that norm.

The last row can even be **negative** as the body escapes. In both examples [one long distance repeatedly shrinks and grows](Reversals.md), and the rates of change of both distances fail to converge.

## When both speeds can settle down

Suppose a body separates from each companion at least linearly in time, while the distance between the companions stays bounded. We allow all positive masses and all signs of the total energy. The [assumptions](../ThreeBody/SpaceFlyoutRay.lean#L23) require no positive lower bound for the pair.

* If the pair stays a positive distance apart at late times, it approaches [one periodic Kepler orbit](Kepler.md), including the phase. **Both outer speeds converge exactly when that orbit is circular and the escape direction is perpendicular to its plane.** The [proof](../ThreeBody/SpatialPassageClassification.lean#L30) also rules out this exception for [planar launches](../ThreeBody/SpatialPassageClassification.lean#L57).
* If the pair gets arbitrarily close at late times, all three speeds [exceed any given bound at the same arbitrarily late ordinary instants](../ThreeBody/SpatialPassageCommon.lean#L55). This includes trajectories with repeated collisions under the specified continuation rule. It also happens in [collision-free examples with prescribed energy and angular momentum](../ThreeBody/SpatialPassageExample.lean#L56). In those examples the speed of each pair grows like the square of time [at the closest passes](../ThreeBody/SpatialPassageMutual.lean#L61).

There is a useful converse. An eventual upper bound on **any one** of the relative speeds [implies a positive lower bound on the separation of B and C](../ThreeBody/SpatialPassageTests.lean#L32) in this escape regime.

## The velocity calculation

Let $`X`$ be the limiting periodic motion of C relative to B, $`Y=\dot X`$, and $`W`$ the limiting velocity of A relative to the center of mass of B and C. With $`m=m_B+m_C`$, the velocities of A relative to B and C approach the periodic functions

```math
W+\frac{m_C}{m}Y(t),\qquad W-\frac{m_B}{m}Y(t).
```

For a nonzero coefficient $`k`$, the speed [converges exactly when](../ThreeBody/SpatialPassageCircle.lean#L49) the length of $`W+kY(t)`$ is constant. Any two different values of a periodic function recur arbitrarily late. Differentiating the squared length and using the Kepler equation gives

```math
W\cdot X+k\,Y\cdot X=0.
```

Subtract the equations for the two coefficients. This forces $`Y\cdot X=0`$, so the radius is constant. Then $`W\cdot X=0`$ throughout the orbit. [Both implications are checked](../ThreeBody/SpatialPassageCriterion.lean#L41).

For **one** side there is a [test at a single phase](../ThreeBody/SpatialPassageTests.lean#L46). Let $`J=X\times Y`$, $`\kappa=Gm`$, and $`E`$ be the dimensionless eccentricity vector of the limiting ellipse. A finite speed limit for that side is equivalent to

```math
W\times J=-k\kappa E.
```

The tip of the velocity vector in a Kepler orbit traces a circle, the classical [Hamilton hodograph](https://arxiv.org/pdf/1509.01286#page=3). The equation says when the translated circle has constant distance from the origin. This test uses the **limiting** orbit. It does not supply its elements from arbitrary initial data.

## How to prove an entire speed interval

The two verified calculations give enclosures at times 72 and 67. From then on, the attraction of A changes the energy and angular momentum of the pair by [bounded amounts](../ThreeBody/SpatialPassageTransfer.lean). Write $`a`$ for an upper bound on minus the pair’s specific energy and $`b`$ for an upper bound on its specific angular momentum magnitude. The conserved total energy gives an upper bound $`c`$ for $`\lVert W\rVert`$.

| State used | $`a`$ | $`b`$ | $`c`$ |
| --- | ---: | ---: | ---: |
| [Burrau at time 72](../ThreeBody/SpatialPassageFirstReading.lean) | 9 | 0.35 | 3 |
| [36–77–85 at time 67](../ThreeBody/SpatialPassageSecondReading.lean) | 14 | 2.75 | 4.7 |

At maximum and minimum separation of the limiting pair, its velocity is perpendicular to its position vector. The [two speed bounds](../ThreeBody/SpatialPassageRanges.lean) are

```math
v_{\rm far}\le \frac{2ab}{\kappa},\qquad
v_{\rm near}\ge \frac{2\kappa}{b}-\frac{2ab}{\kappa}.
```

Multiply by the appropriate mass fraction. Adding $`c`$ at the slow end and subtracting $`c`$ at the fast end gives conservative bounds for each observer. The [strict margins](../ThreeBody/SpatialPassageBands.lean) let the estimates carry over to the real trajectory once its error is small enough. Every interval of a full period includes both phases. [Continuity supplies every intervening value](../ThreeBody/SpatialPassageRecurrent.lean#L54).

## Comparison with the literature

[Chazy, 1922, p. 83](https://www.numdam.org/item/ASENS_1922_3_39__29_0.pdf#page=56) describes hyperbolic–elliptic motion by the growth of two distances and boundedness of the third. [Alekseev, 1981, p. 183](https://www.mathnet.ru/php/getFT.phtml?jrnid=rm&paperid=3000&what=fullteng#page=3) uses the limits of distance divided by time. Both triangles fit this classical description.

The introductory Theorem 1.1 in Guardia, Lamas and Seara’s [arXiv version, p. 2](https://arxiv.org/pdf/2407.17343v1#page=2) and [author-hosted text, p. 3](https://web.mat.upc.edu/tere.m-seara/articles/GuardiaLSCMP2025legal.pdf#page=3) defines each $`r_i`$ as a vector between bodies. Its hyperbolic–elliptic case asks for positive limits of $`\lVert\dot r_i\rVert`$ for both long sides. **Read literally, that condition excludes both triangles.** Their two long distances diverge and the third stays bounded, so none of the other six cases applies either.

Lean [spells out the seven alternatives](../ThreeBody/SpatialPassageList.lean#L46) and [checks the exact exception](../ThreeBody/SpatialPassageClassification.lean#L45). For boundedness it suffices to require a bound at late times, which is weaker than a bound from launch. An independent reader should check the interpretation against the cited versions. The distinction concerns the introductory account of the general problem. The paper’s main theorems concern the planar circular restricted problem, with a different setup. No claim of priority is made for the observation or the underlying Kepler geometry.

Another version appears in [Guardia, Kaloshin and Zhang, Theorem 1.1, preprint p. 1](https://arxiv.org/pdf/1805.00800#page=1). Its hyperbolic–elliptic line as printed uses the same index for a distance going to infinity and a bounded distance. Correcting that index alone leaves the issue with the velocity limits. Even interpreting those velocities as [rates of change of the distances](Reversals.md) does not give the classical statement. These observations concern the summaries of the general problem. Neither restricted-problem result is at issue.

## Reproduction

For the general results, after the [library prerequisites](Verification.md#run-from-source), run

```sh
lake build ThreeBody.SpatialPassageTests ThreeBody.SpatialPassageFirst ThreeBody.SpatialPassageSecond
lake env leanchecker --verbose --fresh ThreeBody.SpatialPassageTests
```

The [first](../ThreeBody/SpatialPassageFirst.lean#L54) and [second](../ThreeBody/SpatialPassageSecond.lean#L32) library theorems take a finite certificate as an input. For the **complete proofs from the initial conditions**, follow [the combined build](Kepler.md#reproduction). [Orbits.lean](../Orbits.lean#L47) supplies both verified certificates. Start with [Measured](../ThreeBody/SpatialPassageMeasured.lean#L48), its [trajectory and clearance fields](../ThreeBody/SpatialPassageWitness.lean#L31) and the definition of [Sweep](../ThreeBody/SpatialPassageRecurrent.lean#L30). The [audit](AuditSpeeds.md) covers the general argument separately from the generated arithmetic.
