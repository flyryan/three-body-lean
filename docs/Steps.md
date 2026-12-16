# How rounding changes a long calculation

[Project](../README.md) · [One series](Series.md) · [Proof index](ProofIndex.md#32-moving-the-center) · [All audited steps](AuditSteps.md) · [Run the tests](../checks/README.md#moving-the-center)

A power series works best close to the point where you start it. So why keep using the same starting point? Calculate a short stretch of the flight, take the numbers you get at the end, and start another series there.

The risk is that every new series starts from numbers you rounded. Even a tiny error could change a close encounter. **Lean bounds the error at every step, even if every rounding error works against you.** The bound holds through exact collisions of two bodies.

![At twenty half steps the original geometric bound requires 135,687,317,688 terms. Moving the center needs at most 1,820 terms.](data/steps.svg)

## What the numbers measure

The [series](Series.md) tracks 26 numbers. Together they describe the positions of the three bodies, the motion and a clock. The calculations above aim to recover this *state* with an absolute error below $`2^{-80}`$, about $`8.27\times 10^{-25}`$. A term is one coefficient with 26 entries. It can take many arithmetic operations to calculate a single term.

Here a **half step** means evaluating a local series at $`u=1/2`$. Each such step covers the same amount of time in the auxiliary clock. The corresponding amount of ordinary time depends on the motion. It can be very small near a collision.

| Half steps | One center, first passing term count | Moving centers, sufficient term count |
| ---: | ---: | ---: |
| 1 | 83 | 90 |
| 2 | 261 | 180 |
| 5 | 7,455 | 450 |
| 10 | 1,973,518 | 900 |
| 20 | 135,687,317,688 | 1,820 |

[Lean proves the last row](../ThreeBody/SpaceTightCost.lean#L51). [Interval arithmetic checks each point in the graph](../checks/series/costs.py). Both methods target [the same instant](../ThreeBody/SpatialCost.lean#L25). These counts compare two ways to guarantee accuracy. The actual error can be smaller, and the counts do not tell us how many seconds a program will take.

## Why the counts differ

After $`m`$ half steps, a calculation from the original center must reach

```math
q_m=\frac{3^m-1}{3^m+1}.
```

The [original bound](../ThreeBody/SpaceTightCost.lean#L32) on the part of the series left out after $`N`$ terms is $`3q_m^N/(1-q_m)`$. Each extra term multiplies that bound by $`q_m`$. For twenty half steps, this factor is about 0.9999999994264. To find the first passing value of $`N`$, the proof [bounds the logarithms](../ThreeBody/SpaceTightLogs.lean#L18). It never has to compute 135 billion coefficients.

Moving the center keeps the absolute value of the local argument at most one half. At each step, every extra term cuts the local tail bound at least in half. We can then allow for errors carried over from earlier steps.

## What the calculation must get right

Choose a precision $`p`$ in bits and a number of steps $`m`$. The [sufficient number of terms per step](../ThreeBody/SpaceTightLocal.lean#L33) is

```math
N=\max(p,4)+\left\lceil \frac{m}{16}\right\rceil+9.
```

For twenty steps and eighty bits, this gives 91 terms per step. Steps may go forward or backward and may have different lengths.

1. **Round the starting state.** Keep the error at most $`2^{-N}`$ in each of eight blocks. Six blocks are four-dimensional vectors, each measured by its Euclidean length. The last two are single numbers.
2. **Correct the center.** The true state lies on a unit sphere. A rounded state $`B`$ can lie just outside it. [Replace it](../ThreeBody/SpatialShrink.lean#L52) by $`2B/(1+\|B\|_2^2)`$, using all 26 entries. This lands inside the closed ball, where the series estimates still apply.
3. **Take the next step.** Sum the first $`N`$ terms from the corrected center. The result you store must be within $`2^{-N}`$ per block of this finite sum. That allowance includes every error in the evaluation. Repeat from the stored result.

[The rounding conditions](../ThreeBody/SpatialChain.lean#L32) use the approximate center available at that step. They never ask for the unknown exact state. Working precision inside the calculation may need to be higher than $`N`$ bits.

### Why the error stays small

Write $`d_i`$ for the Euclidean error in all 26 entries after step $`i`$. The [center correction](../ThreeBody/SpaceTightNorm.lean#L58) increases the **squared** error by at most $`d_i^4/4`$. The [one-step estimate](../ThreeBody/SpaceTightLocal.lean#L16) gives, for $`d_i\le 1/16`$,

```math
d_{i+1}\le \frac{25}{24}d_i+21\cdot2^{-N}.
```

The initial eight block errors give $`d_0\le 3\cdot2^{-N}`$. [Induction](../ThreeBody/SpaceTightChain.lean#L16) gives $`d_i\le(507(25/24)^i-504)2^{-N}`$. Since $`(25/24)^{16}<2`$, the choice of $`N`$ above keeps every error below $`2^{-p}`$ and within the range needed for the next step. [The theorem](../ThreeBody/SpaceTightChain.lean#L41) applies to all allowed roundings.

## Getting positions at a given physical time

Suppose the requested time is noon. The twentieth step might end a little before noon, or long after it. A state error bound alone cannot settle the question.

After a sequence of half steps, try two shorter final steps with rational arguments $`l<r`$. Compute the two endpoint states $`A,B`$ with a common error allowance $`b`$. Write $`X`$ and $`h`$ for the final two entries of a state. The clock reads $`X/h`$. For a requested physical time $`T`$, the [test](../ThreeBody/SpatialBracket.lean#L23) requires

```math
\begin{gathered}
X_A-T h_A<-(1+|T|)b,\\[5pt]
X_B-T h_B>(1+|T|)b.
\end{gathered}
```

These strict margins leave enough room for all the rounding errors. With both arguments in $`[-1/2,1/2]`$, put $`D=b+12(r-l)`$. The remaining tests are

```math
D<1,\qquad 2D < h_A,\qquad 32D<\varepsilon h_A^3.
```

[Passing the test](../ThreeBody/SpatialRoute.lean#L69) certifies the positions reconstructed from the left endpoint to within $`\varepsilon`$. [Restore the center of mass](../ThreeBody/SpatialAdaptive.lean#L73) at the requested time. There is no division by the rate of the clock, which vanishes when two bodies collide.

For every time inside the flight, [a fixed choice of these two final steps works](../ThreeBody/SpatialAdaptive.lean#L29) for all sufficiently accurate endpoint calculations. If a test passes, [the time is inside the flight](../ThreeBody/SpatialAdaptive.lean#L86). With nonzero angular momentum we can also [bound how far to travel in the auxiliary clock](Horizon.md) and [how many terms to allow for a position forecast](Plan.md) before running the calculation.

## Tests on actual motions

The [reproduction scripts](../checks/README.md#moving-the-center) run the twenty steps on four examples with masses 1, 2 and 5. The first starts from a scalene triangle. The other three start with one of the three possible pairs in contact. The physical times reached are small.

| Starting configuration | Approximate time after twenty half steps |
| --- | ---: |
| Scalene triangle | $`9.58\times10^{-8}`$ |
| Bodies 1 and 2 in contact | $`5.06\times10^{-23}`$ |
| Bodies 2 and 3 in contact | $`1.91\times10^{-21}`$ |
| Bodies 3 and 1 in contact | $`2.02\times10^{-22}`$ |

A second test begins ten half steps **before** the known state. From that ordinary start it runs twenty steps forward. In each collision example, step 9 is strictly before contact and step 11 strictly after. The interval at step 10 contains time zero and the exact positions. The [exact examples in Lean](Series.md#a-test-at-each-of-the-three-possible-collisions) establish why the known state is a collision. An interval containing zero would be insufficient evidence by itself.

### An independent check of the arithmetic

[The first program](../checks/series/recenter.py) calculates the local series directly at each rounded center. [The second](../checks/series/recenter_ref.py) starts with an ordinary Taylor series in auxiliary time, then substitutes $`\mathop{\mathrm{atanh}}\nolimits u`$. It keeps only powers below $`N`$ in the composition. Both programs use the same gravitational equations and the same interval library.

For the second calculation write $`C_j`$ for the coefficient of degree $`j`$ in the Taylor series with time scaled by the common width. The [degree-eight and degree-ten estimates](../ThreeBody/SpaceMajorField.lean#L98) give a simple bound. Put $`B=11/10`$. The sum of the norms of the Taylor coefficients weighted by $`16^j`$ is at most $`B`$. Indeed, the initial norm is at most one. If the bound holds through degree $`k`$, integrating the polynomial field bounds the sum through degree $`k+1`$ by

```math
1+\frac{16}{20480}(12B^8+39B^{10})\le B.
```

The coefficients of $`\mathop{\mathrm{atanh}}\nolimits u`$ are nonnegative and its value at $`1/2`$ is below $`2/3`$. After truncating the composition, omitting outer orders $`j\ge J`$ therefore costs at most $`B/24^J`$. The script includes that error and chooses $`J`$ to keep it at most $`2^{-(N+16)}`$. When $`J=N`$, the remaining terms contribute nothing below degree $`N`$.

This last estimate explains the independent numerical check. The Lean theorem about rounding uses its own proof. The [seven close passes](Seven.md) use a different calculation.
