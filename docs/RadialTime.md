# How early could all three bodies collide?

[Main theorem](../ThreeBody/SpatialRadialInterval.lean#L74) · [All audited steps](AuditRadialTime.md) · [Numerical checks](../checks/README.md#checking-the-radial-time)

Give three bodies positive masses and put them at any three distinct points in space. Choose their velocities. Suppose the energy measured in the frame of their center of mass is negative. The points can lie on a line, and the bodies can start by moving apart.

**The starting data give a time before which a triple collision is impossible. They also tell us exactly when the bodies meet at that time.** If they miss that deadline, the motion continues beyond it. It could still end later.

## What decides the answer?

Watch the motion from the center of mass. Imagine drawing one arrow from the center to each body.

1. **Check the velocities.** Is there a single number that turns all three arrows into the three velocity vectors when you multiply by it? A negative number means contraction. A positive one means expansion. Zero means the bodies are momentarily at rest relative to each other.
2. **Check gravity.** Do the three accelerations also come from multiplying the same arrows by a single number? This multiplier must be negative. Such an arrangement of masses and positions is called a *central configuration*.

Both tests must pass for a triple collision at the earliest allowed time. In this case the triangle or line keeps its shape throughout the motion. We can give [its whole time interval](../ThreeBody/SpatialRadialInterval.lean#L65), including the times at which all three bodies meet in the past and future. Those endpoints are excluded from the flight.

If either test fails, the bodies have time left at the deadline. This applies even if two of them have already collided. The proof uses the [specified rule for continuing through a two-body collision](Spatial.md).

## A case where the extra time matters

Take [three unit masses at rest on a line](Safety.md#an-example-at-the-boundary), with coordinates −1, 0 and 1 and gravity constant 4/5. The [quadratic test](../ThreeBody/SpatialWindowExample.lean#L28) stops giving a guarantee at time 1. The radial comparison gives

```math
D=\frac{\pi}{2\sqrt{2}}=1.1107207345\ldots
```

Both scaling tests pass. [Lean proves](../ThreeBody/SpatialEndpointLine.lean#L63) that the motion runs from $`-D`$ to $`D`$ and contains every time from −1.11 to 1.11. The three bodies meet at both endpoints. The [numerical bounds on the time](../ThreeBody/SpatialEndpointLine.lean#L52) are also proved in Lean.

## Same time estimate, different outcomes

Here are two sets of data for three unit masses on a line. For both, set the gravity constant to 429/311. The entries are in body order.

| | First start | Second start |
| --- | --- | --- |
| Positions | −1, 0, 1 | 3/7, −8/7, 5/7 |
| Velocities | 0, 0, 0 | −13/7, 2/7, 11/7 |
| At the common deadline | All three meet | The flight continues |

The center of mass is at rest at zero. Both have zero angular momentum, moment of inertia 2, zero initial rate of change of that moment and energy −2145/622. They therefore give the same time estimate, about 0.8458657127.

In the second start the distances are changing at different rates even though the overall size is momentarily stationary. The first test fails. **Knowing the energy, angular momentum, size and rate of growth does not settle the boundary case.** Lean checks the [input values](../ThreeBody/SpatialEndpointInputs.lean), [common measurements](../ThreeBody/SpatialEndpointTwins.lean#L17), [zero angular momentum](../ThreeBody/SpatialEndpointTwins.lean#L36) and [different outcomes](../ThreeBody/SpatialEndpointTwins.lean#L39). The [independent calculation](../checks/series/radial_time.py) uses fractions.

## Testing rational inputs

For rational numbers, the [program](../checks/README.md#testing-the-collapse-time) decides whether a triple collision occurs at the time given by the formula. You can run this test without computing any part of the trajectory or rounding the time.

* **`collapse`** means the three bodies meet at the estimated time. The [whole interval of motion](../ThreeBody/SpatialRadialVerdict.lean#L55) follows.
* **`continues`** means the bodies have a well-defined motion beyond that time. The answer leaves later collapse open.
* **`nonnegative`** means the energy is zero or positive. This formula requires negative energy.

[Lean checks the meaning of all three answers](../ThreeBody/SpatialRadialVerdict.lean#L42). The velocity test reduces to [one rational equality](../ThreeBody/SpatialRadialCheck.lean#L13). To test the accelerations, the program compares [sums of square roots](../ThreeBody/SpatialForceRadicals.lean#L31) using exact signs. That lets it recognize equality even when the distances themselves are irrational.

### A change in the fortieth decimal place

Give the bodies masses 2, 3 and 5. Put them at $`(1,1,0)`$, $`(1,0,1)`$ and $`(0,1,1)`$. Give all three the velocity $`(3,-4,7)`$ and set the gravity constant to 1. The triangle is equilateral, with side length $`\sqrt2`$. [The test gives `collapse`](../ThreeBody/SpatialEndpointTilt.lean#L24).

Move the first point to $`(1,1,10^{-40})`$ and leave every other number alone. The bodies still have zero angular momentum. Their velocities still pass the scaling test. The accelerations [now fail the test](../ThreeBody/SpatialEndpointTilt.lean#L29), and [the flight continues past its own estimated time](../ThreeBody/SpatialEndpointTilt.lean#L35). Each input has its own deadline. The two examples above on the line share one.

This distinction depends on knowing the inputs exactly. A measurement too coarse to distinguish these triangles cannot determine which answer applies.

## Computing the time

Use positions $`q_i`$ and velocities $`v_i`$ relative to the moving center of mass. Let $`B`$ be the positive magnitude of the gravitational potential energy. Write

```math
\begin{gathered}
I=\sum_i m_i \|q_i\|^2,\qquad r=\sum_i m_i q_i\cdot v_i,\\[5pt]
K=\sum_i m_i\|v_i\|^2,\qquad e=K/2-B<0 .
\end{gathered}
```

Here $`K`$ is **twice** the kinetic energy. Let $`x=\sqrt I`$, $`\ell=\sqrt{-2e}`$, and $`y=r/(\ell x)`$. The sign of $`y`$ records whether the system is growing or shrinking. The [forward time estimate](../ThreeBody/SpatialRadialDuration.lean#L29) is

```math
D=\frac{x}{\ell}\left[(1+y^2)\left(\frac{\pi}{2}+\arctan y\right)+y\right].
```

For a query in the past, [change the sign of the radial rate](../ThreeBody/SpatialRadialSafety.lean#L29). For every time strictly inside the resulting interval, [a positive size bound](../ThreeBody/SpatialRadialSafety.lean#L55) gives a [finite position budget](../ThreeBody/SpatialInputFloor.lean#L63).

The [two exact tests](../ThreeBody/SpatialRadialCentral.lean#L48) are $`v_i=(r/I)q_i`$ and $`a_i=-(B/I)q_i`$ for every body, with $`a_i`$ its Newtonian acceleration. If both pass, the full domain in ordinary time is

```math
(D-P,D),\qquad P=\frac{2\pi B\sqrt I}{\ell^3}.
```

## Why the estimate works

Recompute $`D`$ from the current state during the flight. Let $`t`$ be time already spent. At every ordinary instant [the derivative is](../ThreeBody/SpatialRadialDuration.lean#L55)

```math
\frac{d}{dt}\big(t+D\big)
=\frac{1+y(\pi/2+\arctan y)}{\ell^2}
\left(K-\frac{r^2}{I}\right).
```

The first factor is [strictly positive](../ThreeBody/SpatialRadialWeight.lean#L39). The second is the [squared velocity left over](../ThreeBody/SpatialRadialResidual.lean#L41), weighted by mass, after removing the uniform change of size. Both rotation and changes of shape can contribute.

In Lean the derivative with respect to the regularized clock has an additional nonnegative time factor. The derivative formula is used only away from contacts. The estimate itself extends continuously across a two-body collision. This yields [monotonicity on the whole interval](../ThreeBody/SpatialRadialClock.lean#L37).

There is one more step. A clock estimate must keep the size away from zero to guarantee that physical time actually reaches the target. For $`0\le T<D_0`$ the [proof](../ThreeBody/SpatialRadialFloor.lean#L59) gives

```math
I(t)\ \ge\ \min\left\{I(0),\left(\frac{2\ell(D_0-T)}{\pi}\right)^2\right\}
\quad (0\le t\le T).
```

During contraction the expression in square brackets in the time formula is at most $`\pi/2`$. That gives the bound directly. If the size ever dipped below the bound, [it would have to be increasing throughout the dip](../ThreeBody/SpatialRadialClock.lean#L53). The [clock argument](../ThreeBody/SpatialSizeDeadline.lean#L51) then proves that the target time lies in the motion.

Any positive remaining kinetic term at any regular instant [moves the deadline strictly later](../ThreeBody/SpatialRadialGain.lean#L58). Equality therefore forces velocity to scale with position. Differentiating that identity from the right [forces the acceleration condition](../ThreeBody/SpatialRadialRigidity.lean#L49). Conversely, the two tests determine [a radial Kepler arc](../ThreeBody/SpatialRadialFit.lean#L60). We verify [Newton’s equations](../ThreeBody/SpatialRadialLaws.lean#L31), restore the moving center and use uniqueness of the longest flight to identify [the entire motion and both endpoints](../ThreeBody/SpatialRadialInterval.lean#L30).

## Relation to classical work

The link between central configurations, fixed-shape collapse and one-dimensional Kepler motion is classical. See [Richard Moeckel, *Lectures on Central Configurations*, pp. 6–7](https://www-users.cse.umn.edu/~rmoeckel/notes/CentralConfigurations.pdf#page=6). The result to check here is the lower bound for **arbitrary** negative-energy starts, its validity across binary contacts, and the exact equality test. The Lean proof establishes the stated implications. Historical priority remains open.

The [direct-collapse energy comparison](NegativeEnergy.md) asks about launches with no earlier lineup. This estimate also applies to collinear starts, to earlier lineups and to continued binary collisions. It gives no general test for collapse at an unspecified later time.
