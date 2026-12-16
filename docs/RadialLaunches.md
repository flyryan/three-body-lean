# Can three bodies meet if they start by moving apart?

[Project](../README.md) · [Tests on starting data](StartingData.md) · [Negative energy](NegativeEnergy.md) · [Lean proof index](ProofIndex.md#12-direct-collapse-from-an-equilateral-triangle)

**Yes.** Put masses 1, 2 and 5 at the corners of an equilateral triangle of side one. Use $`G=1`$. Give each body a velocity straight away from the center of mass. Set its speed to $`2\sqrt2`$ times its distance from that center. The triangle grows, stops growing and then falls to a point.

Reverse all three velocities in the center-of-mass frame. The bodies now fall together immediately. The two launches have the same energy. The outward one takes about ten times as long.

| Start | Energy | Exact time to collision | Approximate time |
| --- | ---: | --- | ---: |
| [Inward](../ThreeBody/UnitNegative.lean#L95) | $`-17/2`$ | $`(\pi/2-1)/(2\sqrt2)`$ | 0.201807 |
| [At rest relative to one another](../ThreeBody/UnitNegative.lean#L82) | $`-17`$ | $`\pi/8`$ | 0.392699 |
| [Outward](../ThreeBody/UnitNegative.lean#L103) | $`-17/2`$ | $`(3\pi/2+1)/(2\sqrt2)`$ | 2.019634 |

Lean checks the exact expressions. The decimals are rounded. Changing the velocity of the center of mass translates the motion without changing these times.

## Which starting velocities work?

A **direct collapse** brings all three bodies to one point without any earlier lineup. Take any three positive masses and a noncollinear starting triangle. For a **radial** launch there must be a single number $`c`$ such that

```math
v_i-v_j=-c(q_i-q_j)\qquad\text{for every pair }i,j.
```

A positive $`c`$ means contraction. A negative $`c`$ means expansion. The value zero means relative rest. Comparing side lengths alone would miss sideways motion, so the test uses vectors.

* **Given an equilateral triangle**, [direct collapse occurs exactly when](../ThreeBody/RadialDecision.lean#L73) the launch is radial and either the centered energy is negative or $`c>0`$.
* **Given a radial launch**, [direct collapse occurs exactly when](../ThreeBody/RadialDecision.lean#L44) the triangle is equilateral and either the centered energy is negative or $`c>0`$. In particular, releasing any other triangle [from relative rest](../ThreeBody/RadialDecision.lean#L59) rules out direct collapse.

At nonnegative energy the [equilateral test](StartingData.md) also covers motions with earlier lineups and permitted binary collisions. At negative energy a failed direct test leaves those routes open.

## The entire count for an equilateral start

Let $`I=\sum_i m_i\|q_i-\bar q\|^2`$ be the moment of inertia about the center of mass $`\bar q`$. Put $`R=\sqrt I`$ and $`U=G\sum_{i<j}m_im_j/\|q_i-q_j\|`$. The positive quantity $`U`$ is the magnitude of the binding energy at the starting positions. Fix the center velocity $`b`$. Lean [counts the pairs of arrival time and velocity triple](../ThreeBody/LaunchCounts.lean#L43), including finiteness.

| Centered energy $`e`$ | Direct launches | Initial motion |
| --- | ---: | --- |
| $`e<-U`$ | 0 | No real velocities have this energy |
| $`e=-U`$ | 1 | Relative rest |
| $`-U<e<0`$ | 2 | Inward or outward |
| $`e\ge0`$ | 1 | Inward |

The initial velocities are $`v_i=b-c(q_i-\bar q)`$. Their [energy](../ThreeBody/RadialFormula.lean#L32) is $`c^2 I/2-U`$. At a physically possible negative energy take

```math
c=\pm\sqrt{\frac{2(e+U)}{I}}.
```

These are [all the possibilities](../ThreeBody/RadialFormula.lean#L67). The signs give the same launch at rest. For any fixed triangle, [duration times inward dilation](../ThreeBody/EquilateralCount.lean#L18) decreases strictly as duration increases. Thus every inward trip in the table finishes sooner than the trip from rest, and every outward trip takes longer.

## A lower bound on the time, including earlier lineups

This comparison also applies to a [wider class of motions](StartingData.md#which-motions-count). The starting triangle may have unequal sides. Let $`D=-I'/2`$ in forward physical time. Given any negative lower bound $`-H`$ on the centered energy, put

```math
\begin{gathered}
\kappa = G\sqrt{\frac{(m_1m_2+m_1m_3+m_2m_3)^3}{m_1+m_2+m_3}},\\[5pt]
\lambda=\sqrt{2H},\quad a=\frac{\kappa}{\lambda^2}.
\end{gathered}
```

If all three bodies meet at time $`T`$, then the [velocity bound](../ThreeBody/PhysicalClock.lean#L44) is

```math
T\ \ge\ C(I,D)
=\frac a\lambda\left(\pi-2\arctan\frac{D}{\lambda R}\right)-\frac{D}{\lambda^2}.
```

Use the initial values of $`I,D`$. When the bodies start by spreading out, $`D<0`$ and the bound [exceeds](../ThreeBody/VelocityClock.lean#L34) $`\pi a/\lambda`$. For a fast inward launch the bound may be negative and give no useful information.

At the exact energy $`e=-H`$, [equality requires](../ThreeBody/PhysicalClock.lean#L53) equilateral starting positions and radial velocities. Conversely, every direct fall from an equilateral start at this energy [attains equality](../ThreeBody/EquilateralTime.lean#L77). Use $`D=cI`$ in the formula. In the example $`I=17/8`$, $`U=17`$ and $`\kappa=17\sqrt{17/8}`$.

### Why the time bound works

Write $`K`$ for twice the centered kinetic energy, $`L=K/2+e`$ and $`w=D/R`$. At every ordinary instant $`D'=-L`$. Differentiating the proposed arrival time gives

```math
\frac{d}{dt}\big(t+C(I,D)\big)
=1+\frac{L}{\lambda^2}
+\frac{2a(L-w^2)}{R(\lambda^2+w^2)}.
```

Cauchy–Schwarz and $`U R\ge\kappa`$ imply $`w^2\le 2L+\lambda^2`$ and $`\kappa\le (L+\lambda^2)R`$. If $`L\ge w^2`$ the derivative is positive. Otherwise multiply it by $`\lambda^2R(\lambda^2+w^2)`$. The result is at least $`(L+\lambda^2)R(2L+\lambda^2-w^2)\ge0`$. Equality [forces both input inequalities to be equalities](../ThreeBody/VelocityClock.lean#L53). The [monotonicity proof](../ThreeBody/VelocityMonotone.lean#L59) uses continuity of the size and dilation across admissible binary events.

Close to the final collision, compare with the [equilateral motion](TwoLaunches.md#comparing-the-size-with-an-equilateral-motion) at the same remaining time $`\tau`$. On its short branch let $`r,v>0`$ be its radius and inward speed. The comparison gives $`R\ge r`$ and $`2rD\ge (R^2+r^2)v`$. Thus $`D\ge rv`$ and $`w\ge v`$. The clock decreases in each of these last two inputs, so $`C(I,D)\le C(r^2,rv)=\tau`$. This [bounds every earlier reading](../ThreeBody/VelocityDeadline.lean#L66) without evaluating a velocity at the collision itself.

If the initial bound is sharp, the proposed arrival time stays constant. At the exact energy the two derivative equalities force radial motion and minimum potential at fixed size. The [limit at the starting instant](../ThreeBody/ClockEquality.lean#L42) gives the claim about initial data. For an equilateral direct fall the proof below gives both equalities throughout. The derivative vanishes and $`D`$ tends to zero at the collision. Since $`C(I,D)\ge-D/\lambda^2`$, the constant proposed arrival time is at least $`T`$ as well.

## Why a direct fall must keep the equilateral shape

Run the direct motion backward from the collision. In mass-orthonormal coordinates write its two columns as $`X`$, so $`I=\|X\|^2`$, $`D=\langle X,X'\rangle`$ and $`K=\|X'\|^2`$. The symmetric velocity matrix $`A`$ satisfies $`X'=XA`$, $`A'=-A^2-F`$, where $`F`$ is the gravitational force matrix. For any symmetric matrix $`B`$, write $`B[Y]=\langle YB,Y\rangle`$.

Choose any fixed pair of columns $`Y`$ representing an equilateral triangle. Write $`J=\|Y\|^2`$. The [comparison quantity](../ThreeBody/ShapeDrift.lean#L16) is $`B_0=JD-I A[Y]`$. Its derivative satisfies

```math
I B_0'=J(IK-D^2)+\|IYA-DY\|^2+I\big(I F[Y]-J U\big).
```

All three terms are nonnegative. For the last one, rescale $`Y`$ to the size of $`X`$. The potential is then minimal, since [equality in the shape inequality](../ThreeBody/ShapeEquality.lean#L52) is equivalent to being equilateral. Its [tangent inequality](../ThreeBody/ShapeComparison.lean#L32) in the squared distances gives $`I F[Y]\ge JU`$ with equality only at a minimizing shape.

Near the collision $`A\preceq \mathrm{Id}/t`$, $`I/t\to0`$ and $`D\to0`$. Thus $`B_0`$ starts with [nonnegative lower limit](../ThreeBody/ShapeDrift.lean#L77). At the ordinary end, if the triangle is equilateral, choose $`Y=X`$ there. If instead the launch is radial, $`A`$ is scalar there. Either condition gives $`B_0=0`$ at the endpoint. Monotonicity [forces equality throughout](../ThreeBody/ShapeLock.lean#L39). The first and third terms then give both radial motion and equilateral shape. This proves the [two-way restriction](../ThreeBody/EquilateralOnly.lean#L49).

To see that the allowed launches actually exist, the [fixed-time theorem](DirectCollapse.md) supplies one direct trip at each time. A trip with zero inward dilation exists. On an equilateral triangle it has relative speed zero. Its energy $`-U`$ is the absolute minimum. For each energy strictly between that and zero, the [general existence theorem](../ThreeBody/DirectRange.lean#L50) supplies two distinct launches. Only the two signed rates above are possible, so both work.

## What changes when the sides differ?

Every nonequilateral triangle has a [strictly bounded minimum direct energy](../ThreeBody/StrictSize.lean#L88),

```math
-U < E_{\min}<-\kappa/R.
```

Equality on the left would require relative rest. Equality on the right would require contact with the equilateral comparison at its largest radius. [Contact forces equilateral initial positions](../ThreeBody/StrictSize.lean#L20). This also excludes both endpoints of the [forbidden time interval](../ThreeBody/StrictSize.lean#L37) for a nonequilateral start.

At energy $`-\kappa/R`$ the equilateral triangle has one launch from rest. Every other triangle has [at least two direct launches](../ThreeBody/StrictSize.lean#L94). The exact count near the minimum for arbitrary unequal sides remains open here.
