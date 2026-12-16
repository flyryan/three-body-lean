# How fast must the triangle change shape?

[Project](../README.md) · [Starting data](StartingData.md) · [Two direct launches](TwoLaunches.md) · [Proof index](ProofIndex.md#13-shape-change-during-direct-collapse)

Imagine watching the three bodies through a camera that keeps zooming in so the triangle stays the same size on screen. What happens to its shape?

**If the bodies meet without first lining up, the triangle approaches an equilateral shape.** For any three positive masses, at any energy, Lean proves a bound on how quickly this has to happen. It applies in the plane and in space. It can rule out a proposed launch even when all three sides are getting shorter, angular momentum is zero and the triangle is becoming more equilateral.

This is a necessary test for [direct collapse](DirectCollapse.md). Passing it leaves the outcome open. Failing it leaves open the possibility of collapse after an earlier lineup.

## A launch that fails the test

Take the [example with masses 17, 26 and 41](NegativeEnergy.md#two-launches-with-opposite-starts) and $`G=1/378`$. Choose the following positions and multiply every velocity in the last column by the same positive number $`s`$.

| Body | Position | Velocity before multiplication by $`s`$ |
| --- | --- | --- |
| A | $`(0,0)`$ | $`(0,0)`$ |
| B | $`(1,0)`$ | $`(-7459/7500,-287/30000)`$ |
| C | $`(3/5,7/10)`$ | $`(-2263/3750,-10409/15000)`$ |

Begin with uniform contraction and give B and C a small extra push apart along their common side. Those two changes in momentum cancel. The closest pair still move toward each other, a little more slowly than before.

Choose $`s`$ to give the centered energy $`-35/8`$. With $`U`$ the positive magnitude of the gravitational potential energy, the [exact multiplier](../ThreeBody/SlowTriangle.lean#L82) is

```math
s=\sqrt{\frac{2U-35/4}{12667356701/630000000}}\ \approx\ 0.477498.
```

[All three sides shorten](../ThreeBody/SlowTriangle.lean#L107). The launch [has zero angular momentum](../ThreeBody/SlowTriangle.lean#L30). The shape improves, yet it [cannot produce direct collapse](../ThreeBody/SlowTriangle.lean#L94). At this very energy and with this same center velocity, [exactly two other launches work](../ThreeBody/SlowTriangle.lean#L118).

## Calculating the test from one observation

For each pair $`i,j`$ write $`a_k=\|q_i-q_j\|^2`$ and $`r_k=(q_i-q_j)\cdot(v_i-v_j)`$. Thus $`2r_k`$ is the rate of change of that squared length. Let $`S=a_1+a_2+a_3`$, and let $`A`$ be the ordinary area of the triangle. Define

```math
z=\frac{48 A^2}{S^2}
 =1-\frac{2\big((a_1-a_2)^2+(a_2-a_3)^2+(a_3-a_1)^2\big)}{S^2}.
```

This [shape measurement](../ThreeBody/TriangleScore.lean#L38) ignores overall scale. It is zero on a lineup of distinct bodies, positive on a triangle and [one exactly for an equilateral triangle](../ThreeBody/TriangleScore.lean#L56). At triple collision the ratio itself is undefined. We take a limit.

Its derivative is

```math
z'=\frac{24}{S^3}\left[
      \left(\sum_k a_k^2\right)\left(\sum_k r_k\right)
      -S\sum_k a_k r_k\right].
```

Lean checks the [numerator in physical coordinates](../ThreeBody/ScoreDerivative.lean#L21) and the [derivative from the right](../ThreeBody/RoundFall.lean#L59). On a direct fall, $`z`$ [never decreases](../ThreeBody/RoundFall.lean#L77) and $`z'>0`$ [whenever the sides are unequal](../ThreeBody/RoundFall.lean#L66). This sign check uses no masses or energy.

For the stronger test let $`M`$ be total mass, $`p_k=m_im_j/M`$ for pair $`k`$, $`m=\min_k p_k`$ and $`f=m_1m_2m_3/M`$. The moment of inertia and inward dilation are $`I=\sum_k p_k a_k`$ and $`D=-\sum_k p_k r_k=-I'/2`$. Put

```math
\begin{gathered}
B=\frac{fS}{4z}z',\qquad \kappa=G M\left(\sum_k p_k\right)^{3/2},\\[5pt]
L=1+\max\left(0,\frac{2e\sqrt{I(0)}}{\kappa}\right),
\end{gathered}
```

where $`e`$ is energy relative to the center of mass. In particular $`L=1`$ whenever $`e\le 0`$. Every direct launch [must satisfy](../ThreeBody/ShapeLaunch.lean#L71)

```math
4 L B\ \ge\ m(1-z)D .
```

The bound is useful when the system is contracting. The sign test still applies when it is expanding.

In the example $`z=588/625`$, $`z'=16954s/1953125>0`$ and $`L=1`$. The [exact shortfall](../ThreeBody/SlowTriangle.lean#L69) is

```math
m(1-z)D-4 B=\frac{1870641461}{1378125000}s>0.
```

This excludes every positive multiple of the velocity triple in the table for which the energy stays nonpositive.

## When the speed test gets stronger

If $`D>0`$ and $`z<1`$, use the initial values to form the ratios

```math
r=\frac{B}{m(1-z)D},\qquad C=\frac{2+\sqrt{1-z}}{3}.
```

The [sharper necessary condition](../ThreeBody/SharpLaunch.lean#L51) is

```math
r>0,\qquad r\big(L+2r(L+1)\big)\ \ge\ \frac{1}{2C^2}.
```

The first test requires $`r\ge 1/(4L)`$. At that value the left side of the new inequality is [at most one half](../ThreeBody/SharpBarrier.lean#L37). The right side is strictly larger than one half for every nondegenerate triangle. The improvement grows as the initial shape approaches equilateral.

The reason is geometric. Once we know the initial shape, we have a [bound on the sum of any two squared sides](../ThreeBody/ShapeEnvelope.lean#L40) throughout a direct fall. It cannot exceed $`C`$ times the sum of all three. In the force calculation below, replace $`S`$ by $`CS`$ in the scalar inequality. This gives [the stronger estimate](../ThreeBody/ShapeEnvelope.lean#L69) $`-B'\ge m(1-z)U/(2C^2)`$. Also $`D^2\le(L+1)IU`$. The [comparison argument](../ThreeBody/SharpBarrier.lean#L16) now works for every positive coefficient $`\rho`$ with $`\rho(L+2\rho(L+1))\le 1/(2C^2)`$. It gives $`r\ge\rho`$ for all such coefficients, which yields the stated test.

### What if we change every speed by the same factor?

For a positive factor, the ratio $`r`$ stays fixed. Slowing the bodies down can only decrease $`L`$. Thus a failure of this test [excludes all slower launches in that family](../ThreeBody/ExactRay.lean#L28). Reversal and relative rest already fail the sign test. A separate [upper exclusion](../ThreeBody/ExactRay.lean#L42) uses the minimum inward speed at nonnegative energy.

For the table at the top of this page, these two tests alone [restrict the multiplier](../ThreeBody/SpeedInterval.lean#L55) to

```math
1.146420606783 < s<7.726643608454.
```

Lean checks the [endpoints and adjacent trillionths](../ThreeBody/SpeedInterval.lean#L32). The upper exclusion also rules out the broader collision model with earlier lineups. The open interval only tells us which speeds these two tests leave to check. A [different test using the direction of a single side](Turning.md#can-we-fix-the-launch-by-changing-the-speed) excludes direct collapse on the entire interval.

## How the bound controls the entire fall

Write $`y=(1-z)/z`$ for the departure from an equilateral shape. Choose any integer $`n`$ with $`n m^2\ge 2 f L`$. For equal masses at nonpositive energy, $`n=6`$ works. For the 17–26–41 example at negative energy, $`n=16`$ works. These are sufficient exponents. The proof does not establish that they are optimal.

For all times $`0\le u\le t<T`$ before a direct collision at $`T`$, [Lean proves](../ThreeBody/ShapeDecay.lean#L84)

```math
y(t)^n\,I(u)\ \le\ y(u)^n\,I(t).
```

Since $`I(t)\to0`$ as the collision approaches, $`y(t)\to0`$. Equivalently, [each squared side length divided by the sum of all three tends to one third](../ThreeBody/ShapeLimit.lean#L89). In the disk used for [first alignment](FirstAlignment.md), the [shape tends to the center](../ThreeBody/ShapeLimit.lean#L97).

## Proof of the rate bound

Use forward physical time here. The [fixed equilateral reference comparison](RadialLaunches.md#why-a-direct-fall-must-keep-the-equilateral-shape) runs backward, so its nondecreasing quantity becomes nonincreasing. Divide it by the squared side length of the reference triangle. [Changing coordinates](../ThreeBody/ShapePressure.lean#L66) gives precisely $`B`$ above. The comparison gives $`B\ge0`$ with equality only at an equilateral state.

Let $`x_i=\sqrt{a_i}`$ be the three side lengths, indexed by pair. The kinetic contribution to $`-B'`$ is nonnegative. The [force contribution](../ThreeBody/PhysicalShapeForce.lean#L93) is

```math
GM\sum_{i < j}p_i p_j(x_i^2-x_j^2)(x_j^{-3}-x_i^{-3}).
```

For each pair of lengths $`x,y`$, [a scalar inequality](../ThreeBody/ShapeForce.lean#L14) gives

```math
S^2(x^2-y^2)(y^{-3}-x^{-3})
\ \ge\ 3(x^2-y^2)^2(1/x+1/y).
```

It follows by clearing positive denominators, using $`S\ge x^2+y^2\ge 2xy`$ and $`4(x^2+xy+y^2)\ge3(x+y)^2`$. Collect the terms with each $`1/x_i`$. For each fixed $`i`$, three times the sum of the two squared differences involving $`a_i`$ dominates the sum of all three squared differences. Since $`U=GM\sum_i p_i/x_i`$, [summing](../ThreeBody/ShapeForce.lean#L73) gives

```math
-B'\ge \frac m2(1-z)U.
```

Write $`k=m/(4L)`$. From $`m I\le fS/2`$ we have $`m I z'\le 2B`$. The [energy bounds](../ThreeBody/ShapeEnergy.lean#L49) are $`-D'=U+2e\le LU`$ and $`D^2\le 2LIU`$. At positive energy they use $`I(t)\le I(0)`$ and $`U\sqrt I\ge\kappa`$.

Suppose $`B-k(1-z)D<0`$ somewhere. There $`D>0`$, and

```math
m I z'D \le 2BD < 2k(1-z)D^2
\le m(1-z)IU.
```

Consequently $`z'D\le(1-z)U`$. Substitution shows that $`B-k(1-z)D`$ has [nonpositive derivative wherever it is negative](../ThreeBody/ShapeBarrier.lean#L47). It could never rise back to zero. Yet $`B\ge0`$ and $`D\to0`$ at the collision. The [one-sided comparison](../ThreeBody/ShapeComparisonRate.lean#L99) rules out that possibility without requiring a velocity at the singularity.

Finally $`mS\le I`$. Combining this with the bound on $`B`$ gives $`n I z'\ge 2D(1-z)z`$ when $`D\ge0`$. The sign test gives the same inequality when $`D<0`$. [Differentiating](../ThreeBody/ShapeDecay.lean#L17) shows that $`y^n/I`$ is nonincreasing. This yields the claimed power bound.

## Related work

The connection between triangle height and the first lineup is classical. See [Montgomery on syzygies](https://people.ucsc.edu/~rmont/papers/noSyzygies.pdf) and [Moeckel, Montgomery and Venturelli, Propositions 6–8](https://arxiv.org/pdf/1109.1089#page=16). In particular [Proposition 8](https://arxiv.org/pdf/1109.1089#page=21) describes monotone approach to the Lagrange shape in the negative-energy setting. The comparisons to check here are the explicit inequality on starting velocities and the bound between arbitrary times for all energies. No priority claim is made.
