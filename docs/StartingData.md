# Will these starting velocities lead to triple collision?

[Project](../README.md) · [Direct collapse](DirectCollapse.md) · [Proof index](ProofIndex.md) · [Verification](Verification.md) · [References](References.md#total-collision-and-equilateral-motion)

Give the three bodies positions and velocities. Can we tell whether they will ever meet at the same point without following their paths?

**For an equilateral triangle at zero or positive energy, yes.** Subtract one body's velocity from another's. The difference must point straight along the side, toward the other body. Every side must be shrinking by the same fraction per unit time. The masses can all be different. This [test](../ThreeBody/Equilateral.lean#L84) uses exact data.

[How the velocities are supplied matters](NearCollapse.md). With explicit fractions the equality checks are exact. With a program that supplies arbitrarily accurate approximations they can be undecidable, even if the estimates eventually equal the exact fractions.

**If there is no earlier lineup**, the [equilateral test covers negative energy too](RadialLaunches.md). The bodies can start at relative rest or even move apart, provided that all relative velocities are proportional to the corresponding sides with the same multiplier. On a triangle with unequal sides, any such launch rules out direct collapse.

For **any triangle with unequal sides**, you can [measure the rate of shape change](ShapeRate.md) using just the starting data. During a direct collapse the triangle must become more equilateral, and it must do so fast enough. A launch can fail that test with all three pair distances decreasing and zero angular momentum.

For more general starting data the checks below can rule out many launches. Passing them can leave the answer open. A separate [existence and uniqueness theorem](DirectCollapse.md) counts launches when there is no earlier lineup.

[Run the tests in Lean](ExactLaunch.md) with exact rational inputs, including the two unequal-mass examples and a triangle exactly at the inward-speed threshold.

## A collision at exactly one sixth of a time unit

Use gravity constant $`G=1`$ and an equilateral triangle of side one. The table gives positions and velocities in the same coordinates. The number $`p`$ changes the velocities of A and B along their common side.

| Body | Mass | Position | Velocity |
| --- | ---: | --- | --- |
| A | 1 | $`(0,0)`$ | $`(2p,0)`$ |
| B | 2 | $`(1,0)`$ | $`(-4-p,0)`$ |
| C | 5 | $`(1/2,\sqrt{3}/2)`$ | $`(-2,-2\sqrt{3})`$ |

**At $`p=0`$**, each velocity is $`-4`$ times its position. All three relative velocities pass the test. The centered energy is zero. Lean proves [a direct collision](../ThreeBody/UnitTriangle.lean#L97) at exactly $`T=1/6`$. [Any admissible collision from these data](../ThreeBody/UnitTriangle.lean#L82) must occur at that same time.

**At every $`p>0`$**, the system still has [zero angular momentum](../ThreeBody/UnitTriangle.lean#L62). Its mass-weighted squared size is [decreasing](../ThreeBody/UnitTriangle.lean#L57). Its [centered energy](../ThreeBody/UnitTriangle.lean#L49) is $`8p+3p^2`$. Yet [triple collision is impossible](../ThreeBody/UnitTriangle.lean#L72). In the horizontal direction the velocity of B relative to A would require a contraction rate of $`4+3p`$. The velocity of C relative to B would require $`4+2p`$. Those rates disagree however small $`p`$ is.

This is one way a rounded input can change a yes-or-no answer. A small error in a velocity can matter even when a simulation still shows a very close approach.

A [lower bound on time](RadialLaunches.md#a-lower-bound-on-the-time-including-earlier-lineups) uses both the size and the rate of expansion or contraction. A [negative-energy exclusion](../ThreeBody/KeplerTimes.lean#L95) also applies to motions with earlier lineups. For a specific [triangle with masses 17, 26 and 41](NegativeEnergy.md#two-launches-with-opposite-starts), no collision of all three can occur between times 1.11 and 6.145 inclusive at energy −35/8. Other times still require a test.

## Which motions count?

The bodies are point masses with [positive masses and gravity](../ThreeBody/Masses.lean#L57). Time is physical. All energies and angular momenta below are measured relative to the center of mass. The usual plane and three-dimensional space both fit the proof.

* [`Sundman.Total`](../ThreeBody/TotalApproach.lean#L30) starts with three distinct positions. The initial velocity is the right-hand limit of the velocities and [the right derivative of position](../ThreeBody/TotalApproach.lean#L65). Whenever all three positions are distinct before the final time, the interior equations are [Newton's equations](../ThreeBody/PhysicalForces.lean#L53).
* The positions are continuous through the final time $`T>0`$. Their centered moment of inertia stays positive before $`T`$. At $`T`$ all three positions coincide. No finite velocity is required there.
* Earlier alignments are allowed. After each time before $`T`$ there must be an open interval immediately to its right with no collisions. Earlier two-body collisions require [continuous extensions](../ThreeBody/TotalApproach.lean#L22) of energy, radial momentum and every angular momentum component. Lean derives [conservation of energy](../ThreeBody/TotalApproach.lean#L98) and [conservation of angular momentum](../ThreeBody/TotalApproach.lean#L114) from these assumptions. It does not prove that any particular numerical continuation meets them.
* [`Sundman.classical`](../ThreeBody/ClassicalFall.lean#L46) includes ordinary collision-free motion up to the terminal collision. [`Sundman.of_direct`](../ThreeBody/ClassicalFall.lean#L87) includes every direct fall. [`Sundman.EventuallyCollides`](../ThreeBody/Sundman.lean#L91) asks whether at least one admissible motion starts at the given state and reaches total collision in finite forward time.

## Tests on the initial state

Write $`M=m_1+m_2+m_3`$, $`w_{ij}=m_i m_j/M`$, $`P=\sum_{i<j}w_{ij}`$ and $`\kappa=GMP\sqrt P`$. Set $`x_{ij}=q_j-q_i`$ and $`u_{ij}=v_j-v_i`$. Define

```math
\begin{gathered}
I=\sum_{i < j} w_{ij}\|x_{ij}\|^2,\qquad K=\sum_{i < j} w_{ij}\|u_{ij}\|^2,\\[5pt]
d=-\sum_{i < j}w_{ij}\langle x_{ij},u_{ij}\rangle .
\end{gathered}
```

Here $`I`$ measures squared size, $`K`$ is twice the kinetic energy, and $`d=-I'/2`$. Put $`U=G\sum_{i<j}m_i m_j/\|x_{ij}\|`$ and $`e=K/2-U`$. See [`Masses.relative`](../ThreeBody/PhysicalData.lean#L43), [`Masses.spread`](../ThreeBody/PhysicalData.lean#L48), [`Masses.inward`](../ThreeBody/PhysicalData.lean#L49) and [`Masses.energyOf`](../ThreeBody/PhysicalData.lean#L55).

**At any energy**, a single nonzero component of [angular momentum](../ThreeBody/Momentum.lean#L20) [rules out triple collision](../ThreeBody/Sundman.lean#L94). For a proposed collision time $`T`$, another necessary condition is [the quadratic inequality](../ThreeBody/Sundman.lean#L72)

```math
I_0 - 2d_0 T + eT^2 \le 0 .
```

**At $`e\ge 0`$**, every collision launch must satisfy [all three initial tests](../ThreeBody/Equilateral.lean#L27)

```math
J=0,\qquad d_0>0,\qquad
d_0^2 \ge 2eI_0+2\kappa\sqrt{I_0}.
```

The last inequality measures how much of the velocity must point inward. [Equality forces an equilateral triangle shrinking uniformly](../ThreeBody/RadialEquality.lean#L65). For all other triangles the inequality must be strict. See the [3–4–5 triangle right on the boundary](ExactLaunch.md#an-exact-boundary). The [two time estimates](PositiveTime.md) give these simple bounds on any triple collision.

```math
\frac{2I_0}{3d_0} \le T \le \frac{2I_0^{3/4}}{3\sqrt{2\kappa}} .
```

Both inequalities are [strict at positive energy](../ThreeBody/RadialSeriesImprovement.lean#L38). At zero energy a pure contraction attains the lower bound and an [equilateral collapse attains both](../ThreeBody/RadialSeriesExtremes.lean#L51). A bound on the time of a collision says little about the number of solver steps needed to reach it.

For a [maximal spatial motion](Future.md), reaching the upper deadline is equivalent to avoiding total collapse forever. The [rational input test](../checks/README.md#testing-the-whole-future) can certify that conclusion even when angular momentum is zero.

**For an equilateral start at $`e\ge 0`$**, compute $`c=d_0/I_0`$. The [necessary and sufficient test](../ThreeBody/Equilateral.lean#L84) is

```math
c>0,\qquad u_{12}=-c x_{12},\qquad u_{23}=-c x_{23}.
```

The third equality follows by addition. For given nonnegative energy and center velocity, [exactly one initial velocity triple works](../ThreeBody/Equilateral.lean#L94). Arbitrary real numbers specified by ever more precise approximations may not allow an exact equality test in finite time.

## Why the bounds work

**Angular momentum.** Put $`R=I'/2`$ and $`W=R-et`$. At ordinary times Newton's equations give $`I'=2(W+et)`$ and $`W'=K/2`$. A [comparison argument](../ThreeBody/RegularPieces.lean#L24) carries monotonicity across the allowed binary collisions. Integrating the lower bound on $`I'`$ gives [the quadratic inequality](../ThreeBody/CollapseBarrier.lean#L42). As $`I`$ tends to zero it also gives an upper bound on $`W`$ and the [linear estimate](../ThreeBody/CollapseBarrier.lean#L70) $`I(t)\le C(T-t)`$ for a finite constant $`C`$.

Each component of angular momentum satisfies the [inequality](../ThreeBody/Momentum.lean#L60) $`J^2\le A I K`$. A nonzero $`J`$ would force $`K`$ to grow at least as fast as a positive constant divided by $`T-t`$. Over the first half of **every** remaining time interval, $`W`$ would have to increase by at least the same positive amount. This contradicts its upper bound. The [formal argument](../ThreeBody/CollapseBarrier.lean#L82) needs no limit for the velocities at collision.

**Inward speed.** At fixed $`I`$ the binding $`U`$ is smallest for equal side lengths. Lean proves the [lower bound](../ThreeBody/ShapeMinimum.lean#L77) $`U\sqrt I\ge\kappa`$ by summing a tangent inequality over the three pairs. At $`e\ge 0`$ the quadratic inequality gives $`R<0`$ at every earlier ordinary time. Therefore

```math
\frac{d}{dt}\big(2eI+2\kappa\sqrt I-R^2\big)
=2R\left(\frac{\kappa}{\sqrt I}-U\right)\ge0 .
```

The quantity in parentheses on the left is [nondecreasing](../ThreeBody/RadialBound.lean#L27) and bounded above by $`2eI+2\kappa\sqrt I`$, which tends to zero. This proves the [inward-speed bound](../ThreeBody/RadialBound.lean#L81). It also implies that $`I^{3/4}`$ decreases at least as fast as $`(3/2)\sqrt{2\kappa}`$, giving the [upper time bound](../ThreeBody/CollapseClock.lean#L43).

**Equality.** If the quantity on the left starts at zero, it stays zero. The derivative and the strict sign of $`R`$ [force](../ThreeBody/RadialEquality.lean#L21) $`U\sqrt I=\kappa`$ at every ordinary interior time and [at the start](../ThreeBody/RadialEquality.lean#L48). The [tangent errors](../ThreeBody/BindingGap.lean#L30) are nonnegative and can vanish together [only for three equal sides](../ThreeBody/BindingGap.lean#L69).

An equilateral start [attains the bound](../ThreeBody/ShapeMinimum.lean#L87) $`U\sqrt I=\kappa`$, so $`d^2\ge IK`$. Cauchy–Schwarz gives $`d^2\le IK`$. Equality [forces a common contraction rate](../ThreeBody/PureContraction.lean#L46). Conversely, the [direct-launch theorem](../ThreeBody/PhysicalLaunch.lean#L51) supplies a direct fall at the same energy and center velocity. Its initial velocity must have that form too. [The rate and the three velocities then agree](../ThreeBody/PureContraction.lean#L71), proving [sufficiency](../ThreeBody/Equilateral.lean#L66).

## Why the printed digits matter

In the scalene example let $`G=1`$, $`m=(1,1.01,1.02)`$ and $`q=((0,0),(1,0),(0.49,0.05))`$. Fix zero center velocity and centered energy 1. Lean proves [exactly one direct launch](../ThreeBody/Scalene.lean#L27). A separate calculation reports three launches in total, two with an earlier lineup. **The count of three and the numerical enclosures have no Lean proof here.**

The decimals below are for display. The last column treats each printed velocity as an exact rational number and shows the angular momentum it produces.

| Reported path | A | B | C | Exact centered angular momentum from the printed velocities |
| --- | --- | --- | --- | --- |
| Direct | $`(2.414981,-0.188335)`$ | $`(-2.467809,-0.171635)`$ | $`(0.075986,0.354594)`$ | $`-247577/757500000000`$ |
| Early lineup | $`(2.389388,0.268599)`$ | $`(-2.446323,0.263412)`$ | $`(0.079802,-0.524162)`$ | $`54033/505000000000`$ |
| Late lineup | $`(2.432320,-0.026756)`$ | $`(-2.488950,-0.017539)`$ | $`(0.079921,0.043598)`$ | $`100229/757500000000`$ |

Each of the [three exact numbers](../ThreeBody/Scalene.lean#L44) is nonzero. Consequently [none of the three printed inputs can produce a triple collision](../ThreeBody/Scalene.lean#L49). The proposed solutions use much narrower enclosures of different, unrounded inputs. This test leaves their existence and the count beyond the direct solution for independent review.
