# One series for the whole flight

[Project](../README.md) · [What counts as a flight](Spatial.md) · [Proof index](ProofIndex.md#30-one-series-for-the-whole-flight) · [All audited steps](AuditSeries.md) · [Run the examples](../checks/README.md#finding-positions-from-one-series)

Suppose you want the positions of three bodies at noon. Two of them are due to collide at precisely noon. Their speeds grow without limit as they approach, so a program that needs a speed at every step has a problem.

**We can put a bound on the position error even at noon.** We need two things from the starting data. A series gives positions and a clock together. A finite calculation with that series tells us when we have enough terms to trust the answer.

This is a [series solution in a classical tradition](References.md#continuing-through-two-body-collisions). It can be very slow. The main use of the proof is to say exactly which times have an answer and how to check that answer.

## What Lean proves

Start with three positive masses, a positive gravitational constant, three distinct positions anywhere in space, and any three velocities. The [binary collision rules](Spatial.md#what-counts-as-continuing-the-motion) specify how the two bodies leave contact.

* One set of [coefficients calculated from the starting data](../ThreeBody/SpatialFormula.lean#L50) describes the longest flight in both directions. At an ordinary time it gives velocities as well as positions. At an exact collision it gives positions.
* Pick any physical time and any positive tolerance. A [finite test](../ThreeBody/SpatialForecast.lean#L62) can pass **if and only if** that time lies inside the flight. [Every pass](../ThreeBody/SpatialForecast.lean#L24) bounds the error in each body’s position by the requested tolerance.
* With [nonzero angular momentum about the center of mass](../ThreeBody/SpatialForecast.lean#L78), every real time is inside. With zero angular momentum the flight may also last forever, or it can end at a triple collision. A finite endpoint itself lies outside the interval.

A failed test tells us very little. We may need a tighter bracket, more terms or greater precision. Waiting for a pass cannot in general tell us that all three bodies have already met.

## Why the clock is part of the answer

Use a parameter $`u`$ between −1 and 1. At zero we have the starting state. Increasing $`u`$ moves forward, decreasing it goes backward. The closer we get to the ends of this interval, the more of the flight we can see.

The series gives a state with 26 numbers. The last two, $`X`$ and $`h`$, give physical time $`X/h`$. The denominator is positive throughout. The clock always increases even though its **rate** reaches zero when two bodies meet. Compare that with the [shape of the gap at impact](Spatial.md#why-positions-survive-when-velocities-fail).

To find noon, try two values of $`u`$. Show that one is definitely before noon and the other definitely after. Then narrow that interval. There is [exactly one value in between](../ThreeBody/SpatialFormula.lean#L61) that means noon. This works without ever dividing by the rate of the clock.

## A test at each of the three possible collisions

The examples use masses 1, 2 and 5. We set up each impact at time zero and [move the center of the series back](../ThreeBody/SpatialRebase.lean#L67) to an earlier time. The numerical search receives the new coefficients and the requested physical time. We keep the exact collision parameter aside to check its answer.

| Pair that meets | Gravitational constant | Internal energy | Gap one test interval before and after contact |
|---|---:|---:|---:|
| [1 and 2](../ThreeBody/SpatialCaseProof.lean#L42) | 363/512 | −2 | about 9.86 × 10⁻²⁴ |
| [2 and 3](../ThreeBody/SpatialCaseProof.lean#L60) | 847/12800 | 0 | about 5.93 × 10⁻²⁴ |
| [3 and 1](../ThreeBody/SpatialCaseProof.lean#L78) | 363/1600 | 3 | about 8.49 × 10⁻²⁴ |

**Lean checks** the exact seeds, the change of center from $`u=-1/257`$, contact at physical time zero, the limiting direction of each pair and the law for the gap on both sides. In each case the flight extends for all real times. These are three separate systems with different gravitational constants.

**The [numerical check](../checks/series/certify.py)** verifies distinct positions at the earlier center and requests positions at −10⁻³⁵, 0 and 10⁻³⁵ in the time units of each example. It uses 72 terms and a requested position error of 10⁻²⁷. The gap at zero is exactly zero by construction. The program checks the positions there against the exact contact data. The last column gives rounded values from the two nearby times. A fourth example starts with a scalene triangle whose relative velocities leave its plane. The [reproduction guide](../checks/README.md#finding-positions-from-one-series) separates the exact arithmetic checks from the interval calculations. Those very short runs tell us little about long flights.

## How to reconstruct the series

### 1. Choose bounded coordinates

The [spatial equations](Spatial.md) replace each directed edge by a four-coordinate vector that can pass through zero. Three such vectors and their three conjugate momenta give a 24-coordinate state $`p`$. [Two formulas for each edge](../ThreeBody/SpatialSeeds.lean#L51) cover all possible directions. The choice between valid formulas [does not change the flight](../ThreeBody/SpatialFormula.lean#L58).

Write $`|p|_2^2`$ for the sum of the 24 squares. Include physical time $`t`$ and scale all coordinates by a common factor,

```math
h=(1+|p|_2^2+t^2)^{-1/2},
\qquad B=(hp,ht,h).
```

The normalized state stays on a sphere. With a [change of clock](../ThreeBody/SpatialMeter.lean#L24), its derivative with respect to a new parameter $`s`$ is a [polynomial field](../ThreeBody/SpaceSphereData.lean) $`F(B)`$ with parts of degrees 8 and 10. The parameter [ranges over the entire real line](../ThreeBody/SpatialAll.lean#L50). One key step is a [lower bound on the scaled perimeter](../ThreeBody/SpatialFloor.lean#L55) on any finite stretch of the new clock. It prevents loss of the time coordinate or a total collision at finite $`s`$.

### 2. Put the whole line inside an interval

Let $`e`$ be the energy in the frame of the center of mass. Use

```math
\begin{gathered}
P=\max\left(1,\sum_{i=1}^3 \frac1{m_i}
    +G(m_1m_2+m_2m_3+m_3m_1)+|e|\right),\\[5pt]
\delta=\frac1{20480P}.
\end{gathered}
```

The solution [extends to complex values](../ThreeBody/SpaceExplicit.lean#L16) with $`|\mathop{\mathrm{Im}}\nolimits s|<\delta`$, with a bound independent of where we are on the real line. This lets us use the single substitution

```math
s=\frac{\delta}{2}\log\frac{1+u}{1-u},
\qquad -1 < u<1.
```

The [complex unit disk](../ThreeBody/SpatialDisc.lean) maps inside that strip. The series $`B(u)=\sum_{n\ge0}a_n u^n`$ therefore converges everywhere we need it. The proof [bounds every coefficient](../ThreeBody/SpatialTaylor.lean#L52) by 3 in the maximum of the six four-vector norms and the two scalar magnitudes.

### 3. Compute the coefficients

The [first term](../ThreeBody/SpatialRead.lean#L20) comes from the given positions and velocities. Write $`A_n(u)=\sum_{j=0}^n a_j u^j`$. Differentiating the change of clock gives $`(1-u^2)B'(u)=\delta F(B(u))`$. Comparing powers gives the [recurrence](../ThreeBody/SpaceSeriesTerm.lean#L43)

```math
(n+1)a_{n+1}=(n-1)a_{n-1}
    +\delta\,[u^n]F(A_n(u)).
```

The first term on the right is zero for $`n=0,1`$. The brackets mean “take the coefficient of the indicated power.” The polynomial inside has degree at most $`10n`$. [Evaluation at the integers from 0 through 10n](../ThreeBody/SpaceFieldSamples.lean#L64) and rational interpolation recover that coefficient exactly. These evaluations use the known polynomial, so none requires a future observation.

The [executable Lean calculation](Arithmetic.md) implements this recurrence. It stores the rows so they can be reused for different values of the argument. The [integer program](Dyadic.md) can increase precision until all the rows meet the accuracy requested by the time search.

### 4. Check the error at a physical time

For rational endpoints $`-1<l<r<1`$, let $`q=\max(|l|,|r|)`$. Keep the first $`N`$ terms, ending with power $`N-1`$. The proof uses two allowances,

```math
E=\frac{3q^N}{1-q},
\qquad D=E+\frac{3(r-l)}{(1-q)^2}.
```

The [first](../ThreeBody/SpatialFormula.lean#L66) covers all omitted terms. The [second](../ThreeBody/SpaceCertVariation.lean) also covers uncertainty in the location of the desired parameter inside the bracket.

Write $`X_N,h_N`$ for the two clock coordinates of the partial sum. For target time $`T`$, check that $`X_N-Th_N`$ is below $`-(1+|T|)E`$ at the left endpoint and above $`(1+|T|)E`$ at the right. This [proves that the clock reaches the target](../ThreeBody/SpaceCertRange.lean#L42). At the midpoint let $`H=h_N((l+r)/2)`$. For requested error $`\varepsilon`$ the [remaining tests](../ThreeBody/SpaceCertificate.lean#L50) are

```math
D<1,\qquad 2D < H,\qquad 32D<\varepsilon H^3.
```

Reconstruct positions from the midpoint, then restore the known motion of the center of mass. [The error bound follows](../ThreeBody/SpaceCertSound.lean#L63). The [converse](../ThreeBody/SpatialForecast.lean#L40) guarantees that for every attainable target, some fixed bracket works for all sufficiently long sums.

## Running the test with fractions

The [executable search](Search.md) also allows for errors in the target time, coefficients and mass fractions. It can start without a bracket and try increasingly precise calculations until it finds one that passes. The [worked examples](../checks/README.md#checking-a-rational-forecast) supply a finite table with enough precision for the four levels the program may try.

## Why this can be expensive

At $`q=1/2`$ the tail allowance halves with every term. At $`q=0.999`$ each extra term cuts it by only a tenth of one percent. Far from the starting point, the parameter approaches 1 or −1 exponentially in the auxiliary clock. The series can be mathematically valid and still cost far too much to use.

[Moving the center](../ThreeBody/SpatialRebase.lean#L29) keeps a nearby target away from the ends of the interval. The [error bound for repeated steps](Steps.md) allows for rounding the starting state and the result of every step. The [seven-encounter computation](Seven.md) uses a separate method and has different assumptions.
