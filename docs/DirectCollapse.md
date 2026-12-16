# Which velocities take a triangle to total collision?

[Research map](ResearchMap.md) · [Proof checks](Verification.md) · [Physical assumptions](../ThreeBody/Incoming.lean#L22) · [Physical theorems](../ThreeBody/PhysicalLaunch.lean#L22) · [Equivalence proof](../ThreeBody/RestoreFall.lean#L77)

Fix the three masses, the position of each body and the velocity of the center of mass. Start with a triangle. A **direct collapse** is a motion in which the three bodies meet at one point without ever lining up earlier. The triangle can grow before it shrinks. A collision of just two bodies on the way would rule out a direct collapse.

All direct falls [approach an equilateral shape](ShapeRate.md#how-the-bound-controls-the-entire-fall). The speed of that approach gives a [test on proposed velocities](ShapeRate.md#calculating-the-test-from-one-observation) even if the masses and all three side lengths differ.

## What determines the launch?

A triangle has several ways to change shape, even while its overall size shrinks at a known rate. It might seem that knowing just a few numbers about the motion would leave many ways to aim it at total collision. The requirement that the triangle never flatten on the way puts a strong constraint on the velocities.

| Extra information at the start | Lean result for a direct collapse |
| --- | --- |
| Time remaining, any positive value | [Exactly one set of velocities](../ThreeBody/PhysicalLaunch.lean#L22) |
| Energy, if zero or positive | [Exactly one time and one set of velocities](../ThreeBody/PhysicalLaunch.lean#L51) |
| Inward dilation, if zero or positive | [Exactly one time and one set of velocities](../ThreeBody/PhysicalLaunch.lean#L58) |
| Energy and inward dilation together, with any signs | [At most one time and one set of velocities](../ThreeBody/LaunchReadings.lean#L52) |
| Energy below the minimum for this triangle | [No direct launch](../ThreeBody/DirectRange.lean#L59) |
| Energy at the minimum | [At least one direct launch](../ThreeBody/EnergyFloor.lean#L38) |
| Energy strictly between the minimum and zero | [At least two launches with different times](../ThreeBody/DirectRange.lean#L50) |
| Equilateral start, any energy | [Complete count, including the launch from rest](RadialLaunches.md#the-entire-count-for-an-equilateral-start) |
| Relative velocities proportional to the sides, any triangle | [Test for direct collapse](../ThreeBody/RadialDecision.lean#L44) |
| Negative energy in the [range given by the size test](NegativeEnergy.md#exactly-two-launches-from-a-size-test) | [Exactly two launches with separate time windows](../ThreeBody/TwoNegative.lean#L62) |

The **inward dilation** measures how fast the system’s mass-weighted squared size $`I`$ is decreasing. In the direction of collapse it is $`-I'/2`$. It is negative if the bodies start by spreading apart. The energy is measured relative to the moving center of mass.

For prescribed time, [`physical_graph`](../ThreeBody/PhysicalLaunch.lean#L89) also proves continuity. With the masses fixed, small changes in the starting triangle, the center velocity and the time give small changes in the unique launch. This statement is local to triangles that are genuinely two-dimensional and times greater than zero. It gives no numerical error tolerance.

In the row with two prescribed numbers, **at most one** allows the possibility that no launch fits. Knowing that a pair of numbers identifies at most one successful launch also leaves another question. Do the actual velocity vectors match that launch? Two sets of vectors can have the same energy and dilation.

The [measurement argument](Measurements.md#two-derivatives-at-the-start-of-a-direct-collapse) expresses these results in exact right derivatives of the moment of inertia at the start. It also identifies when one measurement ceases to determine a unique direct launch.

## Why negative energy needs care

**Lean checked.** For each starting triangle there is a [lowest possible energy](../ThreeBody/DirectRange.lean#L59) for direct collapse. This number is negative. It [varies continuously](../ThreeBody/EnergyFloor.lean#L69) with the initial positions for fixed masses and gravity. For every triangle a [size test](TwoLaunches.md) gives an explicit range of negative energies with exactly two launches. Counting the launches at all remaining negative energies is an open question in the formal proof.

**Unequal masses.** For masses 17, 26 and 41 with $`G=1/378`$, take the triangle with vertices $`(0,0)`$, $`(1,0)`$ and $`(3/5,7/10)`$. At energy $`-35/8`$, Lean proves that [exactly two direct launches work](../ThreeBody/UnequalLaunch.lean#L62). One shrinks at once and the other expands first. The [separate calculation](../checks/README.md#negative-energy) narrows the two arrival times.

The [negative-energy guide](NegativeEnergy.md) explains a different example in which both launches begin by shrinking. The two times are less than a millionth of a time unit apart.

## What Lean checks in physical coordinates

Take three labeled position vectors $`q_1,q_2,q_3`$ and initial velocities $`v_1,v_2,v_3`$. The [masses and gravitational constant](../ThreeBody/Masses.lean#L57) are positive. The [definition of a fall](../ThreeBody/Incoming.lean#L22) uses ordinary time, from the known triangle at $`0`$ to a single common position at $`T`$. The triangle has positive squared area on $`[0,T)`$. On $`(0,T)`$ the velocities are the derivatives of the positions and [the three accelerations](../ThreeBody/PhysicalForces.lean#L53) are

```math
\dot v_i=G\sum_{j\ne i}m_j\frac{q_j-q_i}{\lVert q_j-q_i\rVert^3}.
```

Positions are continuous through both ends. Velocities tend to the specified starting values from the right. [`Fall.starting_velocity`](../ThreeBody/LaunchReadings.lean#L22) proves that these are the actual right derivatives. The definition leaves velocities at the singular end unconstrained.

The [mass-weighted squared size](../ThreeBody/PhysicalData.lean#L67) $`I`$ is the sum of $`m_i\lVert q_i-q_{\rm cm}\rVert^2`$. The energy uses the same centered expression on velocities, divided by two, minus the positive gravitational potential. [`Fall.starting_dilation`](../ThreeBody/LaunchReadings.lean#L31) proves that the [pairwise formula for inward dilation](../ThreeBody/PhysicalData.lean#L49) is exactly $`-I'(0+)/2`$.

To remove translation, take the gaps $`q_2-q_1`$ and $`q_3-q_2`$ and make a fixed linear change to two columns with the standard kinetic metric. [`Masses.project_accel`](../ThreeBody/PhysicalForces.lean#L72) proves that the original three accelerations become the two-column force. [`Gaps.xy_rank`](../ThreeBody/ForceFrame.lean#L81) preserves the noncollinearity test. [`Fall.flight`](../ThreeBody/Incoming.lean#L76) reverses a physical fall into a solution of the reduced equations. Conversely [`Flight.lift`](../ThreeBody/RestoreFall.lean#L46) restores the center of mass in uniform motion and checks all three equations, the starting velocities and the common endpoint. [`physical_iff`](../ThreeBody/RestoreFall.lean#L77) combines the two implications.

## The argument

Read the motion backward, with total collision at time zero and the prescribed triangle at time $`T`$. In coordinates that remove the center of mass and normalize the kinetic energy, write $`P=(x,y)`$ for the two position columns. Let

```math
\begin{gathered}
I=\lVert P\rVert^2,\qquad d=\langle P,P'\rangle,\\[5pt]
e=\tfrac12\lVert P'\rVert^2-V(P),\qquad W_P=2d(T)-3eT.
\end{gathered}
```

Here $`V`$ is the positive sum of gravitational terms. In this time convention $`d(T)`$ equals the inward dilation of the original launch. [Flight](../ThreeBody/Flight.lean) requires a continuous departure from zero, full rank at positive times through the endpoint, Newton’s equations in the interior and finite limiting velocities at the regular end. It imposes no value of the energy or angular momentum.

The [initial estimates](../ThreeBody/FlightInitial.lean) prove that $`K(t)=d(t)-et`$ starts at zero, has derivative $`\lVert P'(t)\rVert^2/2`$, and obeys $`I(t)\le 2tK(t)`$. Angular momentum vanishes. Full rank then gives a symmetric matrix $`R_P`$ satisfying $`P'=P R_P`$. Write $`R_P[Q]=\mathop{\mathrm{tr}}\nolimits(R_P Q^\top Q)`$.

### Two paths of the same duration

For two direct paths $`P,Q`$ with energies $`e_P,e_Q`$, set

```math
B(t)=4d_Q(t)-3d_P(t)-R_P(t)[Q(t)]+6(e_P-e_Q)t.
```

The [comparison identity](../ThreeBody/FlightCompare.lean) gives $`B'`$ as a sum of two nonnegative terms. One is $`\lVert Q'-QR_P\rVert^2`$. The other comes from convexity of the potential as a function of the squared pair distances. The bound $`R_P(t)\preceq \mathrm{Id}/t`$ and the initial estimates give $`\liminf_{t\downarrow 0}B(t)\ge0`$.

At a common endpoint the two comparisons with $`P`$ and $`Q`$ exchanged sum to zero. Both must vanish throughout. The square term forces equality of the velocities at the endpoint. This argument compares **all** direct solutions satisfying the hypotheses.

If $`Q(T)=sP(T)`$ for $`s>0`$, the same calculation gives

```math
2W_Q\ge 2W_P+(s^2-1)d_P(T).
```

For $`s\ne1`$ the inequality is strict. Equality would force every pair distance to agree. Applying the [inequality in both directions](../ThreeBody/Supports.lean) gives $`d_Q(T)>s^2d_P(T)`$ for $`s>1`$. [Newtonian scaling](../ThreeBody/FlightScale.lean) multiplies time by $`u^3`$, positions by $`u^2`$, dilation by $`u`$ and energy by $`1/u^2`$. These facts give [strict ordering for nonnegative dilation or energy](../ThreeBody/ClockOrder.lean).

### Why the two numbers suffice even for an expanding start

The [out-and-back comparison](../ThreeBody/Fold.lean) gives a bound that does not even require a common endpoint. Compare $`P`$ of duration $`T`$ with any direct arc $`Q`$ of duration $`T/2`$. Follow $`Q`$ forward for half the interval and backward for the other half. Apply the inequality on each open half separately. The comparison value changes by $`-4W_Q`$ at the turn. At time $`T`$ the comparison path has returned to zero. The result is

```math
2W_P-d_P(T)\le 4W_Q.
```

No physical reversal of velocity is proposed. This is a test path in an inequality.

Suppose two arcs of durations $`T>S`$ have equal energy $`e`$ and equal dilation $`d<0`$. Rescale the shorter arc using $`T=2c^3 S`$. The bound becomes $`2W_P-d\le 4cW_Q`$. If $`c\ge1`$, then $`W_P\ge2c^3W_Q`$ from the formula for $`W`$, contradicting $`d<0`$ and $`W_Q>0`$. Thus $`T<2S`$.

Now impose the common endpoint and put $`T=u^3 S`$. Then $`1<u<2`$. Comparing the longer arc with the rescaled shorter arc at the common time gives

```math
0<(4u-3-u^4)d+6eS(u^3-u).
```

But $`eS\le d<0`$ since $`K(S)\ge0`$, and

```math
6(u^3-u)-(u^4-4u+3)=(u-1)(-u^3+5u^2+5u+3)>0.
```

The right side of the strict inequality is therefore negative. This rules out different durations. Fixed-time uniqueness finishes [`Flight.pair_unique`](../ThreeBody/DirectPair.lean).

### Why a launch exists for any prescribed time

First scale the duration to one. Replace each inverse distance $`1/r`$ in the potential by $`1/\sqrt{r^2+\delta}`$ with $`\delta>0`$. This keeps the force finite at collision. [Minimize](../ThreeBody/FixedMinimum.lean) the resulting action over paths from zero to the prescribed triangle. The [first variation](../ThreeBody/FixedVariation.lean) gives the softened equations of motion.

If a minimizing path lined up before reaching its target, one could reflect the earlier part while fixing the lineup. This would leave the action unchanged. The reflected path would have to solve the same smooth equation through the join. [Uniqueness for that equation](../ThreeBody/FixedMirror.lean) would force the final triangle to lie on the same line.

Let $`K_\delta`$ be the integral of half the squared speed. The [uniform estimate](../ThreeBody/FixedBounds.lean) gives

```math
K_\delta \le I(1)+V(P(1)).
```

The right side depends only on the prescribed triangle. This is what allows the softening to approach zero. The paths have a convergent subsequence. The [limit argument](../ThreeBody/FlightExists.lean) keeps the two columns independent at each positive time. The [endpoint velocities](../ThreeBody/RegularFinish.lean) have limits since the forces stay bounded near the final triangle. Scaling restores any positive duration.

Finally, [convergence of the velocity vectors](../ThreeBody/EndpointSpeeds.lean) and [uniqueness of the limit](../ThreeBody/LaunchLimit.lean) give continuous dependence on both the prescribed triangle and the duration.

### Why the answer changes at zero energy

With the triangle fixed, let $`e(T)`$ and $`d(T)`$ be the energy and inward dilation of the unique launch with travel time $`T`$. They are [continuous](../ThreeBody/FlightGraph.lean#L65). To see what values they can take, fix a comparison arc $`Q`$ of duration $`S`$ and put $`T=2u^3S`$. Write $`I`$ for the squared size of the prescribed triangle. The [duration estimates](../ThreeBody/DurationEstimates.lean#L26) give

```math
\begin{gathered}
\frac{I}{T}-\frac{4uW_Q}{3}\le d(T)\le\frac{I}{T},\\[5pt]
\frac{I}{2T}-\frac{4uW_Q}{3}\le e(T)T\le\frac{I}{2T}.
\end{gathered}
```

For a [short enough trip](../ThreeBody/DurationEstimates.lean#L62), both quantities exceed any prescribed nonnegative number. For long trips the bounds force $`e(T)`$ close to zero. We still need its sign.

Let $`J=\det(P(T)^\top P(T))>0`$. If $`d(T)\ge0`$, the positive semidefinite matrix $`\mathrm{Id}-T R_P(T)`$ gives the [speed estimate](../ThreeBody/LongSpeed.lean#L73)

```math
T^2\lVert P'(T)\rVert^2\le I+I^3/J.
```

For large $`T`$ this forces the energy close to $`-V(P(T))<0`$, contradicting the approach to zero. Thus one can find arbitrarily long trips with $`d(T)<0`$. Since $`d(T)-e(T)T\ge0`$, their energy is negative. See [`Schedule.small_negative`](../ThreeBody/DurationEstimates.lean#L114).

Continuous variation from a short trip to a long one now gives every nonnegative value of either $`e`$ or $`d`$. The earlier inequalities give uniqueness. To see why two trips occur at a common negative energy, pick one duration $`b`$ with $`e(b)<0`$. Any target strictly between $`e(b)`$ and zero is reached once or more **before** $`b`$ and again **after** $`b`$, on the way back toward zero. The velocities must differ because [one launch cannot have two direct collision times](../ThreeBody/InverseLaunch.lean#L36).

### Why there is a lowest energy

Take a reference arc of duration one with action $`W>0`$. Fix any $`a>0`$ and a positive lower bound $`i`$ on initial squared size. Put $`C=1+W/a`$. The [comparison estimate](../ThreeBody/TimeWindow.lean#L25) gives a finite interval for every trip with $`e(T)\le -a`$ and $`I\ge i`$.

```math
\frac{i}{4CW} < T<2C^3.
```

Choose one trip of negative energy and use that energy as $`-a`$. Every trip with lower energy lies inside this same interval. The [minimum on the closed interval](../ThreeBody/EnergyFloor.lean#L38) is therefore the global minimum. A nearby triangle still has squared size bounded below by a common positive number. This lets the [continuity argument](../ThreeBody/EnergyFloor.lean#L69) compare minima on a common interval. It does not require the time of the minimum to be unique.

The [two-launch theorem](../ThreeBody/DirectRange.lean#L50) now applies to the entire interval strictly between that minimum and zero. One more comparison gives a useful test. If a trip at energy $`e\le0`$ and duration $`T`$ starts with inward dilation at least $`-eT`$, [every shorter direct trip has higher energy](../ThreeBody/ShortBranch.lean#L47).

## Scope of the formalization

The existence and continuity proofs assume a finite-dimensional real inner product space (Lean’s `ProperSpace` assumption here). This includes two and three spatial dimensions. The Lean results use the two-column model with a finite, nonempty collection of positive inverse-distance terms. The [coordinate transformations](../ThreeBody/Coordinates.lean) give the mass metric and potential for three positive masses. [Masses](../ThreeBody/Masses.lean) supplies a frame for every ordering. The [physical launch theorems](../ThreeBody/PhysicalLaunch.lean) specialize the reduced results to ordinary triples. They do not compute the velocities from a requested accuracy or search through previous alignments. A [separate test on supplied velocities](StartingData.md) allows earlier alignments and gives an exact answer for equilateral starts at nonnegative energy.
