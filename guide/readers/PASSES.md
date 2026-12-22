<a name="what-counts-as-a-close-pass"></a>

# Close encounters, collision and recurrence

[Overview](../START-HERE.md) · [Verification](../CHECKING.md#falls-and-close-passes) · [Escape](ESCAPE.md)

For a threshold $`R>0`$, count visits by the connected components of the times when the least pair distance is below $`R`$. One component can contain several local minima.

<a name="seven-visits-or-seven-minima"></a>

## Seven encounters through time 12

For the [specified perturbation of the 3–4–5 release](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SevenVelocity.lean#L19) and $`R=0.6`$, there are seven visits, each with one strict minimum. The close pairs alternate between B–C and A–C. The smallest separation, about 0.00853, occurs on the fifth visit.

An enclosure isolates the minima and verifies intervening times at which all pairs are outside the band. A separate computation scales the initial velocity triple by a common factor in $`[-2,2]`$, including [release from rest](ESCAPE.md).

**Verification.** Lean proves the implication from successful checks. Acceptance of the two 478-step files for the first example and the 480-step family computation relies on running the checker.

[Plot and data](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Encounters.md) · [Implication](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceNewtonEventResult.lean#L64) · [Velocity range](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Ribbon.md#what-lean-checked) · [Reproduction](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/checks/README.md#checking-the-full-speed-range)

<a name="how-can-the-gap-tend-to-zero-without-a-collision"></a>

## Zero infimum without collision

Let $`G=m_A=m_B=m_C=1`$. Put $`q_B=(-1/2,0)`$, $`q_C=(1/2,0)`$, $`q_A=(300,400)`$. Give B and C vertical velocities $`-k/2`$ and $`k/2`$, and A radial outward speed $`p`$.

For $`p=1`$ there is exactly one $`k_*\in[-0.01,0.01]`$ for which the angular momentum of B–C tends to zero. At this value (approximately −0.000001804) the orbit is collision-free for all future time. Along the local minima of the pair distance $`r`$, one has $`t^4r(t)\to D`$ with $`0.04\le D\le0.06`$.

The remaining tidal torque gives a nonzero term of order $`t^{-2}`$ in the angular momentum. The distance at a close approach is asymptotically proportional to its square. Excluding earlier collisions requires a separate argument and the exact value of $`k_*`$.

[Construction](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/NearMisses.md) · [Unit-speed theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialAverageExample.lean#L65) · [Bounds](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialAverageBounds.lean#L53) · [What rounding changes](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Collisions.md)

<a name="can-you-single-out-a-pass-thousands-of-revolutions-ahead"></a>

## Isolating a late minimum

For $`k=-0.0000018031521`$ exactly and $`1\le p\le1.0000000003`$, the **19,640th pass** attains the smallest distance. It lies between $`5.8\times10^{-29}`$ and $`7.3\times10^{-29}`$. There is no collision.

For each such speed the closed interval of radius $`5\times10^{-13}`$ about that value of $`k`$ contains exactly **22** collision velocities. Comparing the limiting angular momentum with the residual torque at each pass distinguishes neighbouring minima.

[Reading guide](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Precision.md) · [Kernel result](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/WaveSevenResults.lean#L25) · [Checks](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Precision.md#check-or-challenge-the-result)

<a name="could-watching-for-longer-make-a-rare-event-look-common"></a>

## Distribution and waiting time

Choose $`k`$ uniformly on $`[-0.01,0.01]`$ at $`p=1`$. The probability of ever attaining $`r<R`$ is asymptotic to a positive constant times $`R^{1/3}`$. Write $`P`$ for the limiting period at $`k_*`$, and put $`T_R=(P^2 D/R)^{1/6}`$. Conditional on a visit, its limiting probability by time $`z T_R`$ as $`R\downarrow0`$ is

```math
\begin{cases}
2z/3 & 0 \lt z \le 1,\\
1-1/(3z^2) & z \gt 1.
\end{cases}
```

The intervals of admissible velocities around successive collision settings have width of order $`R^{1/2}`$ and their centres have spacing of order $`n^{-3}`$. Overlap begins at pass numbers of order $`R^{-1/6}`$. The limiting period converts this count into elapsed time.

[Probability](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Chance.md) · [Scale law](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialTubeRatio.lean#L23) · [Waiting time](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Waiting.md) · [Both clocks](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialWaitResults.lean#L37)

<a name="when-must-the-same-two-bodies-collide-again-and-again"></a>

## Which escapes have infinitely many collisions?

Assume A recedes at least linearly from B and C while their mutual distance remains bounded. Use the specified continuation through binaries. Arbitrarily late collisions occur exactly when the following conditions hold at an ordinary instant. The B–C relative velocity is parallel to their separation (zero is allowed), and either all relative positions and velocities lie on that line, or B and C have equal masses and A’s position and velocity relative to their midpoint lie in the perpendicular bisecting plane.

With unit masses and gravity, place A 24 units above a stationary unit pair. Give A upward speed one and a horizontal component $`2^{-100}`$. The latter preserves the symmetry if perpendicular to B–C and destroys it if parallel. Successive terms of the torque expansion exclude late collisions whenever one of the terms survives. The recurrence criterion presupposes escape.

[Worked examples](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Recurrence.md) · [Launch criterion](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpaceFlyoutCoulombInitial.lean#L56) · [Proof and Lévy’s question](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/LongRange.md)
