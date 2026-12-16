# Choosing how close the bodies pass

[Two velocities for a chosen gap](../ThreeBody/SpaceFlyoutPeriInverse.lean#L66) · [A fully checked example](../ThreeBody/SpaceFlyoutPeriBox.lean#L44) · [Try the calculator](#run-the-calculator) · [Proof index](AuditAiming.md)

**Choose a small gap.** You can ask for that gap on a particular pass, or you can ask for the gaps on successive passes to settle down to that value. Either question has exactly two answers in the launch interval below. For the second question we can also identify a launch that keeps the bodies safely apart at all times.

These are statements about Newtonian point masses. A body with physical size could make contact long before its center reached a distance this small.

## An example checked in Lean, including the numbers

All masses and the gravitational constant equal one. Start B and C one unit apart at (−½, 0) and (½, 0). Give them velocities (0, −k/2) and (0, k/2). Start A at (300, 400), moving directly away from the origin at speed $`p`$.

[Pick any combination](../ThreeBody/SpaceFlyoutPeriBox.lean#L44) in these two intervals.

| Input | Minimum | Maximum |
| --- | ---: | ---: |
| Outward speed of A | 1 | 1.00004 |
| Sideways velocity of C relative to B | −0.00000186317 | −0.00000186315 |

A escapes. B and C remain paired and **all three bodies avoid collision forever**. Take the target distance $`R=2^{-50}`$, about $`8.88\times10^{-16}`$ times the starting distance of B from C.

* At every future time the distance between B and C exceeds $`0.96R`$.
* At every [close pass with index at least 1,015,279](../ThreeBody/SpaceFlyoutPeriBox.lean#L54), that distance is less than $`1.04R`$. The first pass has index zero. This is a sufficient threshold. The gaps may reach the requested range earlier.
* [Every local minimum after time 6,091,674](../ThreeBody/SpaceFlyoutPeriBox.lean#L59) obeys the same bounds. The distance can be much larger between minima.

Lean proves the result for the whole rectangle from [rational bounds on the tuned velocity](../ThreeBody/SpaceFlyoutPeriBox.lean#L21). No program output or simulated trajectory supplies an assumption. [The underlying statement](../ThreeBody/SpaceFlyoutPeriGuarantee.lean#L23) gives existence and covers every maximal motion with those inputs.

## Two answers to an exact question

Keep the same masses and starting positions. Vary $`k`$ from −0.01 to 0.01 at fixed speed $`p\ge1`$ or at fixed total energy $`E\ge-2/3`$. At fixed energy the speed of A adjusts with $`k`$. The proofs also cover the [more general speed rules](Collisions.md#the-collision-sequence).

For any target satisfying

```math
0 < R\le\frac{39601}{1600000000}=0.000024750625,
```

choose [either measurement](../ThreeBody/SpaceFlyoutPeriSample.lean#L56).

1. The distance at any one specified closest pass.
2. The limit of the distances at successive closest passes.

[Exactly two velocities](../ThreeBody/SpaceFlyoutPeriInverse.lean#L66) give the chosen value for the chosen measurement. At zero there is [one velocity](../ThreeBody/SpaceFlyoutPeriInverse.lean#L60). These are counts within the stated interval and geometry. The theorem does not count solutions above this range.

**Why two?** Record twice the square root of the gap with the sign of the pair’s angular momentum. For the limiting gap use the sign of the limiting angular momentum. This [signed reading](../ThreeBody/SpaceFlyoutPeriMap.lean#L37) increases continuously with $`k`$. A positive distance $`R`$ corresponds to two readings, $`-2\sqrt R`$ and $`2\sqrt R`$. Each occurs exactly once. A [bound on the inverse](../ThreeBody/SpaceFlyoutPeriInverse.lean#L41) says that increasing the signed reading by $`x`$ increases the required velocity by between $`125x/126`$ and $`125x/124`$. The bound holds independently of the pass number.

[How close the bodies get over the entire flight](Spacing.md#between-two-successive-collisions) can be very different from the limiting gap we ask for here.

## Which of the two is safe?

For a **limiting gap**, the [two launches](../ThreeBody/SpaceFlyoutPeriBranches.lean#L24) lie on opposite sides of the [tuned velocity](Tuning.md). The lower one always gives collision-free escape. Its distance between B and C stays at least $`0.96R`$ throughout the future.

The higher one has exactly one collision if $`R`$ is on a particular list. Otherwise every pass is collision-free. The list has one entry $`R_n`$ for each pass. To obtain it, take the unique launch that collides on pass $`n`$, follow the regularized motion through that contact, and find its limiting gap. This is why a positive limiting gap can coexist with a collision at a finite time.

The [exceptional gaps](../ThreeBody/SpaceFlyoutPeriExceptional.lean#L60) are positive, strictly decreasing and all below $`10^{-10}`$. If $`r_n^{\ast}`$ is the distance on pass $`n`$ of the tuned, collision-free launch, [Lean gives a direct comparison](../ThreeBody/SpaceFlyoutPeriExchange.lean#L41) for every pass.

```math
\left|\frac{R_n}{r_n^{\ast}}-1\right|\le
\frac{33}{1920+1.8(n+1)}.
```

In particular, [the leading coefficient is the same](../ThreeBody/SpaceFlyoutPeriQuartic.lean#L65). With the limiting period $`P`$ and distance constant $`D`$ from [the tuned launch](Sensitivity.md#where-the-collision-velocities-accumulate),

```math
\lim_{n\to\infty}(n+1)^4R_n=D/P^4.
```

For a **specified finite pass**, the target controls that pass only. An exact positive gap there leaves open whether a different pass contains a collision.

To [calculate both answers and allow for rounding](Spin.md#an-example-with-room-to-round), use [WaveDistance](../WaveDistance.lean) for the small distances it supports. The test below gives a separate way to obtain a safe interval.

## A calculator for safe intervals

The executable solves a related problem with a tolerance. Choose an integer $`b\ge8`$ and request a distance $`R=2^{-2b}`$. Specify a rational speed or energy. The program returns an entire interval of starting velocities for which the distance between B and C stays above $`0.96R`$ at all times. At every minimum [from this index onward](../ThreeBody/SpaceFlyoutPeriCounts.lean#L37) it also stays below $`1.04R`$.

```math
N=\left\lfloor\sqrt{30720\cdot2^b}\right\rfloor.
```

The limiting gap is strictly between those two bounds. With center numerator $`i`$ and denominator $`q=2^{b+8}`$, the interval is $`[(i-2)/q,(i+2)/q]`$. This covers every real value between the endpoints, including [five consecutive values on the grid](../ThreeBody/SpaceFlyoutPeriProgram.lean#L85).

[The total algorithm](../ThreeBody/SpaceFlyoutPeriProgram.lean#L63) can fall back on the slower [trial orbit calculation](Tuning.md) until it has enough precision. Its cost can be high. [The executable](../WaveBand.lean) uses the [fast version](../ThreeBody/SpaceFlyoutPeriProgram.lean#L83) and reports insufficient precision if the supplied settings cannot give the guarantee.

### Results from running the program

| Requested distance | Cases | First guaranteed index | Exact output |
| --- | ---: | ---: | --- |
| $`2^{-56}`$ | 14 | 2,871,643 | [28-bit request](../checks/shooting/band28.txt) |
| $`2^{-66}`$ | 14 | 16,244,469 | [33-bit request](../checks/shooting/band33.txt) |
| $`2^{-152}`$ | 1 | 48,178,185,661,771 | [76-bit request](../checks/shooting/band76.txt) |

The last run uses speed one. Its target is about $`1.75\times10^{-46}`$. The program calculates a bound on the pass number from the inputs. It never simulates 48 trillion passes.

The kernel checks the implication from a successful result to the physical guarantees. The individual rows rely on the Lean runtime. [A separate Python check](../checks/shooting/bands.py) confirms their arithmetic against the [velocity enclosures](Wave.md#how-narrow-are-the-intervals). The checks rejected seven changed output fields in each of the three runs. For an explicit result independent of these evaluations, use [the rectangle above](#an-example-checked-in-lean-including-the-numbers).

## Run the calculator

From the repository root with [Lean installed](Verification.md), run

```sh
lake build ThreeBody.SpaceFlyoutPeriBox
lake env leanchecker --fresh ThreeBody.SpaceFlyoutPeriBox
lake env lean --run WaveBand.lean 28 192 6 6 p 1 1 e -1 2
```

The first number selects $`b`$. The next three are working precision, polynomial order and refinement count. Each remaining triple gives speed (`p`) or energy (`e`), a numerator and a denominator. The final three fields in each output row are $`i,q,N`$.

[Reproduce all 29 runs or check the saved output](../checks/shooting/README.md#safe-intervals).
