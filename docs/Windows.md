# When do the closest passes begin and end?

[Starting positions and velocities](Collisions.md#an-example-with-exact-starting-data) · [Main theorem](../ThreeBody/SpatialProfileResults.lean#L23) · [Quarter-distance example](../ThreeBody/SpatialProfileQuarter.lean#L28) · [Proof index](AuditWindows.md)

**How long after launch will two bodies make their first and last visits within a chosen distance?** For the distance chosen here, the wait for the last visit approaches √3 times the wait for the first, about 1.73. Here is the experiment.

* The third body escapes. The other two swing past each other over and over. The distances at their closest passes settle toward a value $`L`$.
* Watch for the pair to come within a quarter of $`L`$. Start both clocks at launch. Stop one clock at the first such instant and the other at the last.
* Start with a sideways velocity just above the critical value. Repeat the experiment with the difference getting smaller. The last reading divided by the first [tends to √3](../ThreeBody/SpatialProfileQuarter.lean#L28).

The distance $`L`$ belongs to the launch being tested. It changes when the velocity changes. Each reading measures elapsed time since launch. The pair can move well apart between visits.

![The limiting curve dips through 25 percent at 0.816 times the predicted closest time and rises back through it at 1.414 times that time.](data/timing.svg)

The curve shows the **smallest distance during the next ten time units**, divided by $`L`$, in the limit described below. At 1 on the horizontal axis this fraction tends to zero. [Only countably many launches produce a collision](Collisions.md).

## Which launches?

Use [three unit masses with gravity constant one](Collisions.md#an-example-with-exact-starting-data). A starts at $`(300,400)`$ and moves directly outward. B and C start one unit apart on the horizontal axis, centered at the origin. Their velocities are $`(0,-k/2)`$ and $`(0,k/2)`$. Vary $`k`$ between −0.01 and 0.01. Hold [A’s initial speed](../ThreeBody/SpatialProfileResults.lean#L56) fixed at $`p\ge1`$, or hold [total energy](../ThreeBody/SpatialProfileResults.lean#L59) fixed at $`E\ge-2/3`$.

A particular velocity $`k_{\ast}`$ makes the pair miss each other by smaller and smaller distances forever. At that velocity $`L=0`$. For the timing experiment take $`\Delta=k-k_{\ast}>0`$ and let it shrink toward zero. Then $`L>0`$ for each launch. The proof includes special velocities where the pair actually collides once and continues under the [binary collision rule](Spatial.md).

## Predicting the times

The family determines two [constants](Spacing.md). The time between successive close passes tends to $`P`$. If $`k_n`$ makes the pair collide on pass $`n`$, counting from zero, then $`(n+1)^2(k_n-k_{\ast})`$ tends to $`c>0`$. Define the predicted time of closest approach by

```math
A=cP^2,\qquad T=\sqrt{A/\Delta}.
```

[Every time of global closest approach](../ThreeBody/SpatialProfileClosest.lean#L38) divided by $`T`$ tends to one. This covers **both** times when [two passes tie](Closest.md). Make the launch error four times smaller and the predicted wait doubles.

For $`0<b<1`$, record all times when the separation is at most $`b^2L`$. For every sufficiently small positive launch error there is a first time and a last time. [Lean proves](../ThreeBody/SpatialProfilePhysical.lean#L23)

```math
\begin{aligned} t_{\rm first}/T&\to 1/\sqrt{1+b},\\ t_{\rm last}/T&\to 1/\sqrt{1-b}. \end{aligned}
```

[Dividing the last time by the first](../ThreeBody/SpatialProfileLast.lean#L40) cancels the calibration. The ratio tends to

```math
\sqrt{\frac{1+b}{1-b}}.
```

| Gap | First / $`T`$ | Last / $`T`$ | Ratio |
| --- | ---: | ---: | ---: |
| $`L/9`$ | 0.866 | 1.225 | $`\sqrt 2`$ |
| $`L/4`$ | 0.816 | 1.414 | $`\sqrt 3`$ |
| $`9L/16`$ | 0.756 | 2.000 | $`\sqrt 7`$ |

The decimals are rounded limits. For example, if $`T`$ is 30,000 time units, the quarter-distance rule gives leading estimates of about 24,495 and 42,426. The theorem gives no numerical tolerance for that particular $`T`$. For a specific velocity interval with rigorous bounds, see [the separate forecast near pass 19,640](Boxes.md). For an example with rigorous finite bounds, [the midpoint launch](Precision.md) has a unique closest time between 30,849.6538 and 30,849.6551.

## Why a short observation works

The pair moves so quickly through a close pass that an observation at a single chosen instant could miss it. Take the smallest separation $`m(t)`$ during $`[t,t+10]`$. [Every such window contains a local minimum](../ThreeBody/SpatialWaitWitness.lean#L31). The proof also [handles an endpoint of the window](../ThreeBody/SpatialProfileWindow.lean#L41) giving the smallest reading.

Fix any $`x>0`$. Combine the window estimate below with [the late-gap law](../ThreeBody/SpatialSmoothLate.lean#L29), $`L/\Delta^2\to Q`$. As the launch approaches the tuned velocity from above,

```math
\frac{m(xT)}{L}\longrightarrow (1-x^{-2})^2.
```

Solving $`(1-x^{-2})^2=b^2`$ gives the two times in the table. The proof has to do more than intersect the curve with a horizontal line. It has to exclude earlier and later visits, including very short ones.

* Replace $`b`$ by any slightly smaller positive number in the time formulas. [Every ten-unit window starting inside this narrower interval](../ThreeBody/SpatialProfileLow.lean#L44) contains a visit below the original threshold, for all sufficiently small positive launch errors.
* Replace $`b`$ by any slightly larger number below one. [No visit is possible outside the wider interval](../ThreeBody/SpatialProfileHigh.lean#L35), even at a single instant, once the error is sufficiently small.

## What the proof controls

Write $`r(t)`$ for the actual B–C distance, $`L=\liminf_{t\to\infty}r(t)`$ and $`Q`$ for the [quadratic response coefficient](Sensitivity.md). The [uniform estimate](../ThreeBody/SpatialProfileUniform.lean#L26) works from **either side** as $`\Delta\to0`$ and $`t\to\infty`$, with no condition on their relative rates.

```math
\begin{aligned} m(t)&=Q(\Delta-A/t^2)^2\\ &\quad+o\big((|\Delta|+1/t^2)^2\big). \end{aligned}
```

The error is small compared with the square of the **sum** of the two scales. When the leading term cancels, the estimate alone cannot decide whether the pair touches. The [finer distance law](Spacing.md) and the [classification of all closest passes](Closest.md) address that question.

The [converse](../ThreeBody/SpatialProfileStatement.lean#L43) concerns the instantaneous distance. For nonzero launch errors tending to zero, if $`r(t)/\Delta^2\to0`$ at any chosen nonnegative times, then eventually $`\Delta>0`$, the times diverge and $`\Delta t^2\to A`$. This includes a time selected by a measurement rule, without assuming it is a local minimum.

## Scope and related work

[Jacques Lévy’s 1943 thesis, sections 15–19](https://www.numdam.org/item/THESE_1943__252__1_0.pdf#page=37) already studies motions with infinitely many approaches and the dependence on initial conditions. The specific question here concerns the changing launch and the observation time together. The result is for the stated family. A comparison with earlier quantitative estimates would help establish its novelty.

The [waiting-time distribution](Waiting.md) draws a velocity at random and shrinks a fixed distance target. The clock here uses a specified launch and a fraction of its own late gap.

## Check the proof

After [setting up Lean](Verification.md), run

```sh
lake build ThreeBody.SpatialProfileResults
lake env leanchecker --fresh ThreeBody.SpatialProfileResults
```

Start with the [physical initial data](../ThreeBody/SpatialProfileStatement.lean#L24), [visit set and inner and outer intervals](../ThreeBody/SpatialProfileVisits.lean#L21), [first and last times](../ThreeBody/SpatialProfilePhysical.lean#L23) and [quarter-distance example](../ThreeBody/SpatialProfileQuarter.lean#L28). The [proof index](AuditWindows.md) lists the declarations.
