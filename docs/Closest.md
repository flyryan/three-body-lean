# Which pass comes closest?

[Initial conditions](Collisions.md#an-example-with-exact-starting-data) · [All closest times](../ThreeBody/SpaceFlyoutStepsReport.lean#L29) · [The best velocity between collisions](../ThreeBody/SpaceFlyoutStepsResult.lean#L27) · [Proof index](AuditClosest.md)

**There can be one closest pass, a tie between two consecutive passes, or no closest pass at all.** For this family, the starting velocity determines which of the three happens.

In the [three-body experiment](Collisions.md), A escapes while B and C move around each other. Start counting passes at $`n=0`$. Fix A’s speed $`p\ge1`$ or the total energy $`E\ge-2/3`$. Vary the sideways velocity $`k`$ of C relative to B between −0.01 and 0.01.

Let $`k_n`$ be the velocity giving a collision on pass $`n`$. These velocities decrease to $`k_{\ast}`$. Between every two consecutive collision velocities, there is [one velocity](../ThreeBody/SpaceFlyoutStepsSlots.lean#L25) $`b_n`$ at which those two passes tie for closest.

```math
k_0>b_0>k_1>b_1>k_2>b_2>\cdots\longrightarrow k_{\ast}.
```

## Reading the answer from the velocity

| Starting velocity | When are B and C closest? |
| --- | --- |
| $`k>b_0`$ | On the first pass. |
| $`b_{n+1}<k<b_n`$ | Only on pass $`n+1`$, including a collision if $`k=k_{n+1}`$. |
| $`k=b_n`$ | [Exactly twice](../ThreeBody/SpaceFlyoutStepsAttainment.lean#L36), on passes $`n`$ and $`n+1`$. Both gaps are positive. |
| $`k=k_{\ast}`$ | Every pass comes closer than the one before it. The gaps approach zero without contact. |
| $`k<k_{\ast}`$ | Every pass comes closer. The gaps approach a positive value that the pair never reaches. |

The final row is easy to miss. Even a collision-free orbit with a positive lower bound on distance need never have a closest instant. On the other side of $`k_{\ast}`$, the gaps [eventually increase toward their limit](../ThreeBody/SpaceFlyoutStepsInfimum.lean#L62) from below.

## How much room is there between collisions?

Suppose the launch must lie between $`k_{n+1}`$ and $`k_n`$. Which velocity gives the greatest possible separation on the worst pass?

[The unique answer is the tie](../ThreeBody/SpaceFlyoutStepsOptimum.lean#L48). Moving away from it in either direction brings one of the two passes closer. Write $`d=k_n-k_{n+1}`$ for the width of the interval. Measure the position of the tie from the lower end. It lies between **49.6% and 50.4%** of the way across, even in the first interval.

Let $`M(k)`$ be the greatest lower bound on distance over all future times. Lean gives [two bounds](../ThreeBody/SpaceFlyoutStepsOptimum.lean#L59) at the best setting and [one error bound](../ThreeBody/SpaceFlyoutStepsEnvelope.lean#L84) valid throughout the entire launch range.

```math
\begin{gathered}
\frac{(0.496d)^2}{4}\le M(b_n)\le\frac{(0.504d)^2}{4},\\[5pt]
\left|\sqrt{M(k)}-\sqrt{M(k')}\right|\le 0.504\,|k-k'|.
\end{gathered}
```

The [spacing law](Spacing.md) explains why the available room shrinks so rapidly as the pass number grows.

## Why only consecutive passes can tie for closest

1. Give each gap a sign using the pair’s angular momentum. The [signed reading](../ThreeBody/SpaceFlyoutPeriMap.lean#L25) is twice the square root of the gap with that sign. At a collision the reading is zero.
2. At a fixed launch, [the readings strictly increase from pass to pass](../ThreeBody/SpaceFlyoutStepsRising.lean#L42). The proof bounds each change in angular momentum and controls the simultaneous change in energy. If two readings have the same magnitude, one must be negative and the other positive. Every reading in between has smaller magnitude.
3. As the launch velocity increases, the two readings both increase. Their sum [vanishes at exactly one velocity](../ThreeBody/SpaceFlyoutStepsDivider.lean#L47). That is where the two gaps [exchange order](../ThreeBody/SpaceFlyoutStepsExchange.lean#L43).
4. The proof checks [every physical time](../ThreeBody/SpaceFlyoutStepsNearest.lean#L73) and applies to [every maximal flight](../ThreeBody/SpaceFlyoutStepsResult.lean#L51) with these data, including the specified continuation through contact.

[The first visit within a given distance](Waiting.md) may be much earlier than the closest pass. Its timing distribution is a separate question.

For [a narrow interval of velocities](Precision.md), Lean places every closest instant between times 30,833.9458 and 30,866.9339. It also identifies [21 settings where two passes tie](../ThreeBody/WaveSevenResults.lean#L25) for each fixed outward speed.

As the launch approaches the limiting velocity from above, [every time of closest approach follows the same timing law](Windows.md). This includes both tied passes.

## Check the proof

After [setting up Lean](Verification.md), run

```sh
lake build ThreeBody.SpaceFlyoutStepsResult
lake env leanchecker --fresh ThreeBody.SpaceFlyoutStepsResult
```

The last two declarations give the [fixed-speed](../ThreeBody/SpaceFlyoutStepsResult.lean#L70) and [fixed-energy](../ThreeBody/SpaceFlyoutStepsResult.lean#L72) versions. The boundaries are defined as exact real numbers. A finite measurement can leave the ordering unresolved near a boundary.
