# When can a photograph be taken?

[Project](../README.md) · [All three cases in Lean](../ThreeBody/LineSchedule.lean#L85) · [Proof index](ProofIndex.md#25-time-and-energy-for-every-photograph) · [Reconstructing the motion](Snapshots.md)

Someone held three bodies still at the corners of a triangle, then let go. You have a photograph taken after release, either before or exactly when the bodies first lined up. The picture shows their positions, with labels and scale. You know the masses and the strength of gravity. **Which elapsed times could fit?**

| What the picture shows | Possible times since release | Possible total energies |
|---|---|---|
| A triangle | Every positive time | Between $`-U`$ and 0 |
| Three distinct points on a line | Every time strictly above a positive limit $`T_*`$ | Between $`-h_*`$ and 0 |
| Two or all three bodies together | Every positive time | Every negative energy |

All endpoints are excluded. Each row describes two ways to specify the same history. Choosing an allowed time fixes the energy. Choosing an allowed energy fixes the time. A longer wait corresponds to a higher energy, meaning one closer to zero. Both conversions are continuous. The [joint theorem](../ThreeBody/LineSchedule.lean#L85) includes the three cases and rules out every pair of readings outside the stated correspondence.

At a triangle the [whole history is unique in the given coordinates](Snapshots.md). A line leaves a choice of orientation. Every history with the same time is related to every other one by a single rigid motion, which may include reflection. At a collision the theorem covers all earlier velocities and the positions at impact.

## What is special about three distinct points?

Take any proposed lineup of three separate bodies. Try to produce it by dropping a triangle from rest. There are triangles that work for a long wait and none that work for a very short wait. Could there be gaps in between?

[Lean proves there are no gaps.](../ThreeBody/DelaySufficient.lean#L72) The shortest possible times approach a positive value $`T_*`$. Exactly at that value the required starting triangle would already be flat. Raising it off the line gives a genuine release but changes the outcome. There is no fastest starting triangle.

For three equal unit masses, set $`G=1`$ and put the bodies at 0, 0.5 and 1. The [numerical example](OneCutoff.md#an-example-with-equal-masses) gives the estimates

```math
T_* \approx 0.795545,\qquad h_* \approx 2.528737.
```

So a photograph at time 1 fits the estimate, while a photograph at time 0.5 is too early. To reproduce the arithmetic, the [symmetric calculation](../checks/research/verify_brake_map.py) starts with unit span and energy −5. Its limiting span is $`r\approx0.50574737`$ at time $`t\approx0.28613120`$. Scaling that span to 1 gives $`T_*=t/r^{3/2}`$ and $`h_*=5r`$. The decimal inputs come from the transverse calculation outside Lean. The interval descriptions and scaling laws are formal proofs.

## Where the limits come from

Write $`s=(r_{12},r_{23},r_{13})`$ for the distances on the line. First fix the energy at −1. Among attainable multiples $`b s`$ there is [one upper limit](OneCutoff.md) on $`b`$. Its reciprocal is $`\rho(s)`$, called `gauge` in Lean. For a collision define $`\rho(s)=0`$. The function is [continuous](../ThreeBody/GaugeContinuity.lean#L46) on the entire lineup plane and [scales linearly](../ThreeBody/LineGauge.lean#L69) with distance.

For energy $`-h<0`$, [the same function gives all three tests](../ThreeBody/GaugeRange.lean#L26).

| Test | Result |
|---|---|
| $`h\,\rho(s)<1`$ | Exactly one release up to rigid motion |
| $`h\,\rho(s)=1`$ | A limiting record from a flat start |
| $`h\,\rho(s)>1`$ | Outside the closure of the attainable set |

When the positions are distinct, set $`h_*=1/\rho(s)`$. This number is strictly less than the magnitude $`U`$ of the gravitational potential at the lineup. For a triangle $`U=G\sum_{i<j}m_i m_j/r_{ij}`$ itself gives the corresponding energy limit.

Let $`\tau(y)`$ be the arrival time for the record $`y`$ at energy −1. It [extends continuously to the boundary](../ThreeBody/ArrivalClock.lean#L45), where it means the limiting positive time of first alignment. Scaling all lengths by a factor $`b`$ multiplies time by $`b^{3/2}`$ and divides the magnitude of the energy by $`b`$. Therefore

```math
T(h)=\frac{\tau(hs)}{h^{3/2}},\qquad
T_*=\frac{\tau(h_*s)}{h_*^{3/2}} .
```

These identities also give [the exact scaling law](../ThreeBody/LineDelay.lean#L83) for $`T_*`$. Multiplying every distance in the photograph by 4 multiplies the lower time limit by 8. Bringing two bodies together makes $`T_*`$ [tend continuously to zero](../ThreeBody/LineDelay.lean#L68) while $`h_*`$ [tends to infinity](../ThreeBody/GaugeContinuity.lean#L72).

How quickly does the wait shrink? Hold the span fixed and write $`x`$ for the fraction occupied by the close pair. The [close-pair theorem](ClosePair.md#what-a-photograph-can-tell-you) gives the leading constant and the exponent $`3/14`$.

## Why every later time works

The [comparison at the same final positions](../ThreeBody/ArrivalClock.lean#L75) includes the limiting flat release. It proves $`T(h)>T_*`$ for every genuine fall to three distinct points. This strict inequality excludes the endpoint.

Now pick any $`T>T_*`$. Follow the continuous function $`f(h)=\tau(hs)-T h^{3/2}`$ from 0 to $`h_*`$. At zero it is positive because the equilateral collapse at energy −1 takes positive time. At $`h_*`$ it is negative by the choice of $`T`$. It must [vanish somewhere strictly in between](../ThreeBody/DelaySufficient.lean#L26). At that energy the target is attained by a genuine triangle. Strict ordering rules out a second answer.

All of this concerns a release from rest followed until its first alignment. The [general prediction problem](Prediction.md) also allows arbitrary starting velocities and many later encounters.
