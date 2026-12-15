# How likely is a very close pass?

[Initial conditions](Collisions.md#an-example-with-exact-starting-data) · [The physical event](../ThreeBody/SpatialTubeEncounter.lean#L24) · [Main theorem](../ThreeBody/SpatialTubeResults.lean#L20) · [Proof index](AuditChance.md)

**Make a very small target distance eight times smaller. The chance that the pair ever gets that close falls by about half.** This is a limit as the target shrinks to zero. It comes from a proof about the starting velocities. No random trials or stopping time enter the calculation.

## What is random?

Start the same three unit masses in the [escape experiment](Collisions.md#an-example-with-exact-starting-data). B and C are one unit apart. A is far away and moves outward. Choose the sideways velocity $`k`$ of C relative to B uniformly from $`[-0.01,0.01]`$. Intervals of equal length have equal probability.

Fix either A’s speed $`p\ge1`$ or the total energy $`E\ge-2/3`$. At fixed energy, the speed is a prescribed function of the draw. All the randomness is in that one initial choice. Different distributions of positions, velocities or masses are separate questions.

For each positive target $`R`$, count the launch if **at some finite time from launch onward the distance between B and C is strictly less than** $`R`$. A launch counts once even if it gets that close repeatedly. Call the probability $`p_R`$.

## The cube root law

Use the [two constants](Spacing.md#how-far-apart-are-the-collision-velocities) measured in the same velocity coordinate. The spacing of consecutive collision settings is approximately $`2c/(n+1)^3`$. Near their limit, a velocity error $`d`$ from the nearest such setting or its limit gives a closest distance of approximately $`Qd^2`$.

[Lean gives the coefficient](../ThreeBody/SpatialTubeLaw.lean#L42) and the [ratio at any fixed change of scale](../ThreeBody/SpatialTubeRatio.lean#L23). For $`a>0`$,

```math
\lim_{R\downarrow0}\frac{p_R}{R^{1/3}}=150\left(\frac{c}{Q}\right)^{1/3},
\qquad
\lim_{R\downarrow0}\frac{p_{a^3R}}{p_R}=a.
```

| New target | Limiting fraction of the original probability |
| --- | --- |
| $`R/8`$ | [One half](../ThreeBody/SpatialTubeRatio.lean#L43) |
| $`R/27`$ | One third |
| $`R/1000`$ | One tenth |

These ratios do not give a numerical error bar at a chosen finite radius. A physical model with extended objects would need a separate contact rule.

## Could exact collisions explain the result?

No. The collision velocities form a countable sequence. Adding their limiting velocity still gives [a set of length zero](../ThreeBody/SpatialTubeSafe.lean#L27). Removing the whole set leaves [exactly the same length](../ThreeBody/SpatialTubeSafe.lean#L32) of successful launches at every positive target.

Each remaining launch has [positive clearance throughout the future](../ThreeBody/SpatialTubeSafe.lean#L37). Its own lower bound can be tiny. Every positive target still admits [a set of such launches of positive length](../ThreeBody/SpatialTubeSafe.lean#L51).

## Why a cube root?

Imagine drawing a short interval on the velocity axis around every collision setting. For a target distance $`R`$, the relevant radius of these intervals is close to $`\rho=\sqrt{R/Q}`$.

* At first the intervals are separate. Each contributes its full length $`2\rho`$.
* Around pass number $`(c/\rho)^{1/3}`$ the spaces between successive settings become comparable to that length.
* Farther along the sequence the intervals overlap. Their union fills the remaining distance to the limiting setting.

The separate intervals contribute about $`2c^{1/3}\rho^{2/3}`$. The overlapping part contributes about $`c^{1/3}\rho^{2/3}`$. Substituting the radius gives a total velocity length of about $`3(c/Q)^{1/3}R^{1/3}`$. Dividing by the length of the full launch interval, $`1/50`$, gives the factor 150.

## Does the sampling rule matter?

[Choosing some velocities more often](Sampling.md) can change the probability and the wait. Lean gives a necessary and sufficient condition under a local density assumption, and an example where a fourth root replaces the cube root even though exact collisions have probability zero.

## Is there a numerical guarantee at a fixed distance?

Yes. For [a much narrower sampling interval](Risk.md), Lean checks the bound at $`10^{-34}`$, including specified errors in both initial velocities. That interval contains only 22 collision settings. The square-root bounds there and the cube-root limit here apply to different sampling intervals.

## How long should a calculation run?

[The waiting time law](Waiting.md) gives the fraction of successes a calculation would have seen by a given time, in the limit of small target distances. Making the target 64 times smaller roughly quarters the probability of a visit and doubles the median wait among successful launches.

## Where the proof needs care

1. The spacing formula holds in the limit. It gives no guarantee that the spacings decrease at each step. [Separate upper and lower estimates](../ThreeBody/SpatialTubeLength.lean#L53) leave a narrow transition range where individual intervals may behave either way.
2. The [coefficient for the neighborhood length](../ThreeBody/SpatialTubeContent.lean#L49) is a result in one-dimensional geometry. The corresponding [Minkowski dimension](../ThreeBody/SpatialTubeDimension.lean#L40) is one third. This measures the rate at which a thickened set shrinks. The set itself is countable.
3. The distance law is sharp near the limiting velocity. [Isolating a finite number of earlier settings](../ThreeBody/SpatialTubeSandwich.lean#L24) shows their contribution is negligible at the scale of the result.
4. The event in the proof is an actual visit. [A countable union over numbered passes](../ThreeBody/SpatialTubeMeasurable.lean#L25) proves measurability, and [every maximal flight](../ThreeBody/SpatialTubeMeasurable.lean#L44) from the same initial data agrees on whether a visit happens.

### Relation to known results

The relation between gap sizes and neighborhood length is classical. [Lapidus and Pomerance, Theorem 2.2, p. 46](https://math.dartmouth.edu/~carlp/fractal.pdf#page=6) give a criterion in terms of the lengths of complementary intervals in decreasing order. Here the gaps have leading term $`2c/(n+1)^3`$ in **pass order**. Sorting gives the same leading term by bounding the tail above and below by decreasing sequences with arbitrarily close coefficients. The two exterior pieces add only $`2\rho`$ to the length. The Lean proof works directly in pass order.

The questions for this three-body experiment are whether the physical collision velocities have that spacing and whether the true distance event has the required width. Those are the steps to compare with other work on escape.

## Check the proof

After [setting up Lean](Verification.md), run

```sh
lake build ThreeBody.SpatialTubeResults
lake env leanchecker --fresh ThreeBody.SpatialTubeResults
```

The final statements cover [fixed speed](../ThreeBody/SpatialTubeResults.lean#L47) and [fixed energy](../ThreeBody/SpatialTubeResults.lean#L50). The probability is defined as a ratio of ordinary lengths on the real line.
