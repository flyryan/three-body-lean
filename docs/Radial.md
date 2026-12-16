# What orbit is left when one body escapes?

[Theorem](../ThreeBody/SpaceFlyoutRadialRepeat.lean#L70) · [The two cases](../ThreeBody/SpaceFlyoutRadialBranch.lean#L53) · [Search](../ThreeBody/SpaceFlyoutRadialSearch.lean#L29) · [Proof index](AuditAxis.md)

Imagine watching the last two bodies after the third has gone far away. Could you replace them with an isolated pair, set a clock once, and predict where one will be relative to the other with an error that tends to zero?

**Yes, provided the third body escapes at least linearly and the pair stays within some finite distance of each other.** The motion that works is unique. It can even be a straight trip to zero separation and back, repeated on a fixed schedule. In that case the theorem locates every sufficiently late close approach of the real pair.

If the departing body’s speed tends to zero, [a related theorem](SlowPair.md) gives a unique timed orbit in that case too. The estimates below use the stronger escape assumption.

## Exact statement

Use Newtonian gravity in three dimensions with positive masses. Start from three distinct positions. Allow the [prescribed continuation through binary collision](Spatial.md). Let $`x=q_C-q_B`$, $`r=\lVert x\rVert`$, and let $`y`$ point from the center of mass of B and C to A.

For a [maximal solution](../ThreeBody/Spatial.lean#L18) these three conditions are equivalent.

1. The solution exists for all future times. Eventually A is at least $`ct`$ from both other bodies for some $`c>0`$, and $`r`$ stays bounded above.
2. The solution exists for all future times, $`y(t)/t\to W\ne0`$, and some continuous periodic function $`X:\mathbb R\to\mathbb R^3`$ satisfies $`\lVert x(t)-X(t)\rVert\to0`$.
3. The [bounded-pair search](Bounded.md) succeeds at some finite stage, for the corresponding input representation.

[The geometric equivalence](../ThreeBody/SpaceFlyoutRadialRepeat.lean#L70) applies to real initial data. [The rational search theorem](../ThreeBody/SpaceFlyoutRadialSearch.lean#L29) starts with explicit fractions. There is also a [version using interval approximations](../ThreeBody/SpaceFlyoutPartition.lean#L39). A fixed unsuccessful search budget leaves the question open.

The assumption on $`X`$ in condition 2 contains [no force law](../ThreeBody/SpaceFlyoutRadialRepeat.lean#L28). Its periodicity and continuity imply boundedness. The growth of $`y`$ then gives condition 1. Going the other way, the proof constructs $`X`$ and shows that it follows one of two exact laws. [Uniqueness](../ThreeBody/SpaceFlyoutRadialRepeat.lean#L33) concerns the function of physical time. Its period can be written in more than one way.

## The two cases

The specific angular momentum $`J=x\times x'`$ extends by zero at contact and [has a limit](../ThreeBody/SpaceFlyoutReserveOrVisits.lean#L57). The following rates concern all sufficiently late times. Constants can depend on the launch.

| Limit | Motion of the comparison pair | Error in the real pair |
| --- | --- | --- |
| $`J_\infty\ne0`$ | An ordinary [Kepler ellipse](Kepler.md), including a circle | Position and velocity errors are $`O(t^{-2})`$. The distance stays above a positive lower bound. |
| $`J_\infty=0`$ | A [fixed line](../ThreeBody/SpaceFlyoutRadialSpatial.lean#L80) with repeated collision and ejection | Position error is $`O(t^{-4/3})`$. The perpendicular error is at most $`O(t^{-2})`$. There is no uniform velocity claim through contact. |

The default [annulus search](Detector.md) succeeds exactly in the first case. A successful bounded-pair search followed by an unsuccessful finite annulus search cannot distinguish the cases. The [second case](../ThreeBody/SpaceFlyoutRadialSearch.lean#L57) requires that every annulus stage fail.

## When the limiting motion is a line

The limiting motion reaches zero on every cycle. The actual pair may miss on every cycle. [A symmetry test on the starting data](Recurrence.md) distinguishes infinitely many actual contacts from finitely many.

Write $`\kappa=G(m_B+m_C)`$. The limiting specific energy of the pair is $`-\ell^2/2<0`$. Put $`a=\kappa/\ell^2`$ and $`n=\ell^3/\kappa`$. There are a fixed unit vector $`d`$ and a fixed phase $`\theta`$ for which

```math
\psi-\sin\psi=nt+\theta,\qquad X(t)=a(1-\cos\psi)d.
```

This gives a [continuous periodic position](../ThreeBody/SpaceFlyoutRadialEquation.lean#L86) even at contact. Away from contact it satisfies the [radial two-body equation](../ThreeBody/SpaceFlyoutRadialEquation.lean#L68).

**For every sufficiently late cycle there is exactly one strict minimum and one strict maximum of the real separation.** The [schedule theorem](../ThreeBody/SpaceFlyoutRadialCalendar.lean#L63) excludes extra local extrema. For successive integers $`j`$, the errors below are evaluated at the actual event time $`t`$.

| Event | Predicted time | Error in time | Actual separation |
| --- | --- | --- | --- |
| [Closest approach](../ThreeBody/SpaceFlyoutRadialObservations.lean#L31) | $`(2\pi j-\theta)/n`$ | $`O(t^{-2})`$ | $`O(t^{-4})`$ |
| [Farthest point](../ThreeBody/SpaceFlyoutRadialObservations.lean#L39) | $`(2\pi j+\pi-\theta)/n`$ | $`O(t^{-2})`$ | $`2a+O(t^{-3})`$ |

A zero of $`X`$ predicts a close approach. **Whether B and C actually collide is a separate question.** At a sufficiently late minimum they collide exactly when the actual $`J`$ vanishes there. [A family on a line](../ThreeBody/SpaceFlyoutRadialSearch.lean#L78) does collide repeatedly.

[Another family](NearMisses.md) never collides, even though its minimum distances tend to zero. An [angle test](Torque.md) rules out late collisions and gives the exact leading term at the minima. A separate sign argument covers the early passes.

## How the clock survives a collision

The speed of the pair diverges at collision. The scalar $`x\cdot x'`$ has a continuous extension by zero. Set

```math
\begin{gathered}
C=1-\frac{\ell^2 r}{\kappa},\qquad S=\frac{\ell}{\kappa}x\cdot x',\\[5pt]
Z=(C+iS)\exp\bigl(-i(S+nt)\bigr).
\end{gathered}
```

The [derivative of this combination](../ThreeBody/SpaceFlyoutRadialMean.lean#L69) has a cancellation. The singular terms disappear and the remaining derivative is $`O(t^{-3})`$. Thus $`Z`$ approaches a [fixed point on the unit circle](../ThreeBody/SpaceFlyoutRadialRotation.lean#L83) with error $`O(t^{-2})`$. Following the angle continuously gives the timing estimate. Near a collision the inverse of $`\psi-\sin\psi`$ is poorly conditioned. A [global bound for the radius](../ThreeBody/SpaceFlyoutRadialHolder.lean#L49) turns a phase error of order $`t^{-2}`$ into a position error of order $`t^{-4/3}`$.

## What was known

[Chazy, 1922, pp. 85–86](https://www.numdam.org/item/ASENS_1922_3_39__29_0.pdf#page=58) considered angular momentum tending to zero. Page 86 already estimates the angular momentum at order $`t^{-2}`$ and the periapsis distance of the instantaneous two-body ellipse at order $`t^{-4}`$. [Jacques Lévy, 1943, chapter II, sections 15–19](https://www.numdam.org/item/THESE_1943__252__1_0.pdf#page=36) treated the positive-energy problem, discussed infinitely many shrinking minima and gave an existence argument. In particular, compare his [choice of initial data](https://www.numdam.org/item/THESE_1943__252__1_0.pdf#page=48).

Points for independent review include the all-energy hypotheses, estimates for **actual** extrema in physical time, continuation at collisions, uniqueness in three dimensions and the equivalence to an executable search. Historical priority for these statements is open.

## Reproduction

```sh
lake build ThreeBody.SpaceFlyoutRadialSearch
lake env leanchecker --fresh ThreeBody.SpaceFlyoutRadialSearch
```

[Check the full library](Verification.md) · [Review the names and axioms](AuditAxis.md) · [A sharp transition to collision](Axis.md)
