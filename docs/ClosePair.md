# How close do two bodies get at the first lineup?

[Project](../README.md) · [Lean theorem](../ThreeBody/PairSeries.lean#L46) · [Proof index](ProofIndex.md#26-how-a-close-pair-changes-the-first-lineup) · [Numerical check](../checks/verify_close_pair.py)

Put three bodies almost in a straight line. Start them at rest, with two close together and the third far away. Measure the close gap as a fraction of the whole span. How much smaller will that fraction be the first time all three line up?

**Near the end of the [boundary curve](LineupBoundary.md), halving the starting fraction cuts the final fraction by a factor approaching 128.** The number comes from a seventh power. With masses 3, 5 and 4 in that order, a starting fraction of 1/1024 gives a limiting final fraction of about $`1.84318 \times 10^{-21}`$. The two bodies are still separate.

The order of the limits matters. Fix the starting fraction and make the starting triangle flatter and flatter. Record the limit of the first lineups. Then let the starting fraction tend to zero. A perfectly straight starting arrangement is already in line at time zero. The limiting time in this result comes from nearby triangles.

For a triangle released at [any starting angle](Angles.md), measure the final gap relative to its own starting length. That gives a sixth power at most fixed angles and an eighth power at a right angle with unequal pair masses.

## What a photograph can tell you

Suppose the final gap takes up a fraction $`x`$ of the span in a photograph. At a fixed negative energy there is a [cutoff on how wide this lineup can be](OneCutoff.md). At a fixed span there is a [lower limit on how long the fall took](ArrivalTimes.md). Both are sharp. A real triangle can get arbitrarily close to either threshold.

As $`x`$ tends to zero, reducing it by a factor of 16,384 has the following effects in the limit.

| What stays fixed | What changes |
|---|---|
| Total energy | The limiting span grows by a factor of 4. |
| Distance between the two outer bodies | The lower time limit drops by a factor of 8. |

These factors come from $`16\,384=2^{14}`$ and the exponents $`-1/7`$ and $`3/14`$. At an exact [binary collision](BinaryLineups.md), every positive span is possible at the chosen energy and every positive time is possible at the chosen span.

## The precise statement

Take positive masses $`l,m,n`$ in order along the limiting line. The close pair is $`l,m`$. Gravity is $`G>0`$, the energy is $`-h<0`$ in the center-of-mass frame, and the motion begins at rest. Write $`a_0`$ and $`a_T`$ for the initial and final close gaps, and $`r_0,r_T`$ for the corresponding outer spans. Use

```math
\begin{gathered}
\alpha=\frac{a_0}{r_0},\qquad \chi=\frac{a_T}{r_T},\\[5pt]
s=G(l+m),\quad \lambda=Gn,\quad K=\frac{15\pi\lambda}{16s}.
\end{gathered}
```

As $`\alpha\to0^+`$ along this boundary, [Lean checks all three terms](../ThreeBody/PairSeries.lean#L46) in the expansion

```math
\boxed{\displaystyle
\chi=K^2\alpha^7\left(1+\frac72\alpha+\frac{133}{16}\alpha^2+o(\alpha^2)\right).}
```

The little $`o`$ means that dividing the remaining error inside the parentheses by $`\alpha^2`$ gives a quantity tending to zero. Both corrections inside the parentheses are the same for every choice of positive masses. The leading factor depends on the ratio of the third mass to the combined mass of the pair. The proof gives [separate limits for the seventh](../ThreeBody/PairSeries.lean#L66), [eighth](../ThreeBody/PairSeries.lean#L56) and [ninth](../ThreeBody/PairSeries.lean#L46) powers.

The actual gap obeys a [sixth-power law](../ThreeBody/PairReading.lean). The limiting physical duration $`T`$ has a [positive correction](../ThreeBody/PairSeries.lean#L73) to the time the isolated pair would need to collide from rest.

```math
\begin{gathered}
\frac{a_T}{a_0}\sim K^2\alpha^6,\\[5pt]
\frac{T}{a_0^{3/2}}=
\frac{\pi}{2\sqrt{2s}}
\left(1+\frac{11\lambda}{16s}\alpha^3+o(\alpha^3)\right).
\end{gathered}
```

Here $`a_0\to Glm/h`$. It follows that $`a_T r_T^6\to K^2(Glm/h)^7`$. The [inverse argument](../ThreeBody/PairInverse.lean#L82) shows that every small positive final fraction is covered. For a given $`x`$, let $`R_*(x)`$ be the span cutoff at energy $`-h`$ and $`T_*(x)`$ the time infimum for span one. Then

```math
\begin{gathered}
R_*(x)\sim \frac{Glm}{h}\left(\frac{K^2}{x}\right)^{1/7},\\[5pt]
T_*(x)\sim \frac{\pi}{2\sqrt{2s}}\left(\frac{x}{K^2}\right)^{3/14}.
\end{gathered}
```

[Lean proves the exact exponents](../ThreeBody/PairExponents.lean#L62) for the reciprocal cutoff at unit binding and for the time infimum. [Rescaling](../ThreeBody/GaugeRange.lean#L26) gives any negative energy. The comparison of values at an endpoint alone gives no estimate for the derivative of the spacing map.

## Why the seventh power appears

Measure distances in units of $`a_0`$, so the initial gap is one. The third body pulls on each member of the pair. The **difference** of those pulls is of order $`\alpha^3`$ while the close gap is still of order one. This small difference changes the angle at which the pair falls. To find the limiting lineup, we need to follow a small sideways tilt all the way to its first zero.

Let $`a`$ be the close gap, $`u=-\dot a`$ the closing speed, $`\theta`$ the linear response of the relative angle normalized to start at one, and $`W`$ the corresponding angular impulse divided by $`\alpha^3`$. The [linear equation](../ThreeBody/FocusLinear.lean#L28) and [change of coordinates](../ThreeBody/PairMotion.lean#L62) give

```math
\begin{gathered}
\dot a=-u,\qquad \dot u=f/a^2,\\[5pt]
\dot\theta=-\alpha^3 W(1/a^2+j),\qquad \dot W=g a^2\theta .
\end{gathered}
```

The [estimates hold uniformly](../ThreeBody/PairCoefficients.lean#L60) until the tilt reaches zero. In the limit, $`f\to s`$, $`g\to3\lambda`$ and $`j\to0`$. The gap can become tiny, so simply substituting these limits into terms containing $`1/a^2`$ would leave an error we could not control.

The proof follows the combination $`\theta+\alpha^3 uW/s`$. Its two largest derivative terms cancel. At the first zero of $`\theta`$, the [balance](../ThreeBody/PowerTilt.lean#L122) gives $`\alpha^3 u(T)W(T)\to s`$. The [accumulated impulse](../ThreeBody/PowerLimit.lean#L33) tends to $`3\lambda\sqrt{2/s}\,(5\pi/32)`$, a finite positive number. Thus the closing speed grows like $`\alpha^{-3}`$.

Energy gives $`a(T)u(T)^2\to2s`$. Squaring the speed explains the sixth power of the gap. Dividing by a span of order $`1/\alpha`$ gives the **seventh** power of the fraction.

For the higher terms, the [outer motion](../ThreeBody/PairOuter.lean#L62) and the [torque](../ThreeBody/PairQuadratic.lean#L72) are both needed. With $`b=m/(l+m)`$, the close gap carries corrections $`7/2-b`$ and $`133/16-7b/2`$. The normalized final span is $`\alpha r_T=1-b\alpha+o(\alpha^2)`$ in these units. [Dividing the gap by the span](../ThreeBody/PairUniversal.lean#L55) cancels both occurrences of $`b`$.

## Numerical check

Run `python3 checks/verify_close_pair.py` from the repository root after [installing the check dependencies](../checks/README.md). The script uses outward interval arithmetic. The Lean statements are independent of these calculations.

For masses 3, 5 and 4, with $`G=1`$, the columns below are rounded for readability. The last column subtracts the first two terms and divides by $`K^2\alpha^9`$. Its predicted limit is $`133/16=8.3125`$.

| Starting fraction | Final fraction | Measured quadratic coefficient |
|---:|---:|---:|
| 1/32 | $`7.056700\times10^{-11}`$ | 8.904200 |
| 1/128 | $`3.959555\times10^{-15}`$ | 8.453240 |
| 1/1,024 | $`1.843181\times10^{-21}`$ | 8.329846 |
| 1/16,384 | $`6.844402\times10^{-30}`$ | 8.313582 |
| 1/262,144 | $`2.549228\times10^{-38}`$ | 8.312568 |

The [regularized calculation](../checks/verify_close_pair.py#L19) sets $`a=r^2`$ and $`dt/d\sigma=r^2`$. Here $`r`$ is the square root of the gap. It follows $`L=r\theta`$ and stops at a [bracketed first zero](../checks/verify_close_pair.py#L69) while $`r`$ remains positive. A cell can extend past the zero in the auxiliary clock. The physical conclusion only uses the interval up to that zero. The [comparison](../checks/verify_close_pair.py#L134) also solves three less extreme examples with the ordinary [two-by-two matrix equation](../checks/src/brake_map.py). The equations differ and share the same interval integrator.

## Context

Moeckel, Montgomery and Venturelli observed that many first alignments in their equal-mass calculations lay near binary collisions and the boundary of the image. See the [discussion of Figure 5](https://arxiv.org/pdf/1109.1089#page=13) in *From Brake to Syzygy*. The boundary calculation here addresses one precise limit. It gives no distribution for arbitrarily chosen triangles, and it leaves the evolution after first alignment open.
