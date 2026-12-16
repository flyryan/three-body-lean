# Escape when the other two bodies can collide

[Exact example](../ThreeBody/SpaceFlyoutHitReports.lean#L65) · [General criterion](../ThreeBody/SpaceFlyoutDichotomy.lean#L40) · [Search](../ThreeBody/SpaceFlyoutFinder.lean#L122) · [Collision-free alternative](Detection.md) · [All energy signs](Bounded.md)

**Can we know for certain that one body escapes, even if the other two keep hitting each other?** Yes. The example below proves both things happen on the same trajectory. A general test works for any positive masses in space when the total energy in the center-of-mass frame is negative.

Here a collision means two Newtonian point masses meet under the [specified continuation rule](Spatial.md). Physical objects could merge, break or dissipate energy. Those effects are outside the model.

## Infinitely many collisions

Use unit masses and unit gravity. Put all three on a straight line.

| Body | Initial coordinate | Velocity along the line |
| --- | ---: | ---: |
| A | 24 | 1 |
| B | −1/2 | 0 |
| C | 1/2 | 0 |

For **every** $`t\ge 0`$, [Lean checks](../ThreeBody/SpaceFlyoutInfinite.lean#L41) that A is at least $`20+3t/4`$ from each other body. Its distance from their midpoint is at least $`24+3t/4`$. B and C stay at most $`20/13`$ apart.

For **every** $`s\ge0`$, there is at least one time strictly between $`s`$ and $`s+4`$ when B and C coincide. The [combined theorem](../ThreeBody/SpaceFlyoutHitReports.lean#L65) includes all of these collisions on one motion. It does not say the collisions are evenly spaced.

* [The launch calculation](../ThreeBody/SpaceFlyoutSeparation.lean#L34) certifies escape directly in Lean’s kernel. A proved identity rewrites a reciprocal before evaluation.
* [The test remains valid at every contact](../ThreeBody/SpaceFlyoutHitReports.lean#L43). [The existence proof](../ThreeBody/SpaceFlyoutHitReports.lean#L51) gives a collision with a successful test in each window. It does not compute the exact real time of each collision.
* [Every stage of the six-comparison search fails](../ThreeBody/SpaceFlyoutSeparation.lean#L75) on this input. That search requires the pair to remain a positive distance apart at all sufficiently late times.

**Why must the pair collide?** They stay on the same line. If they missed each other for four time units, their separation would have a strictly negative second derivative throughout that interval. Their mutual pull dominates A’s influence. The resulting [lower bound at the midpoint](../ThreeBody/SpaceFlyoutRepeated.lean#L28) would exceed $`20/13`$, contradicting the upper bound. More generally, for motion on the specified axis, [any bounded pair left by a body receding to infinity](../ThreeBody/SpaceFlyoutRepeated.lean#L54) collides in every sufficiently late window of some fixed length. This last statement has no energy restriction.

## What the general search detects

Give the search positive masses $`a,b,c`$, gravity $`G>0`$, three distinct starting positions and any starting velocities. A is the proposed escaper. Set $`d=\min(AB,AC)`$. The [outcome](../ThreeBody/SpaceFlyoutGrowth.lean#L22) means that the motion exists at all sufficiently late times and $`d(t)\ge vt`$ then for some $`v>0`$.

For rational input, [some stage succeeds exactly when](../ThreeBody/SpaceFlyoutFinder.lean#L122) the input is valid, the center-of-mass energy is negative and this outcome holds. A [version for real data](../ThreeBody/SpaceFlyoutFinder.lean#L38) accepts the project’s certified approximations to the input numbers. No finite stopping rule is given for the remaining cases.

| Search | Energy requirement | What it guarantees for B and C |
| --- | --- | --- |
| [`Detect`](Detector.md) | Any sign | A fixed positive minimum and a finite maximum distance after some time, plus [one limiting orbit](Kepler.md) |
| [`Depart`](../ThreeBody/SpaceFlyoutFinder.lean#L122) | Negative | A finite maximum distance after some time. Contacts may recur forever. |
| [`Partition`](Bounded.md) | Any sign | A finite maximum distance after some time. Contacts may recur forever. |

## The test at a single instant

Let $`E<0`$ denote the conserved energy with center-of-mass motion removed. Write $`r=BC`$, let $`z`$ point from the center of mass of B and C to A, and write $`\rho=\lVert z\rVert`$. Define

```math
\begin{gathered}
\Gamma=G(a+b+c),\qquad w=G(ab+ac+bc),\\[5pt]
L=\frac{w}{-E},\qquad p=\min(\rho-2L,\ d-L).
\end{gathered}
```

At a time in the motion, check

```math
p>0,\qquad \dot\rho>0,\qquad \dot\rho^2>\frac{2\Gamma}{p}.
```

When these hold at $`T`$, put $`v=\sqrt{\dot\rho(T)^2-2\Gamma/p(T)}`$. [Every later time exists](../ThreeBody/SpaceFlyoutAdmission.lean#L73), with

```math
\begin{gathered}
r(t)\le L,\qquad p(t)\ge p(T)+v(t-T),\\[5pt]
d(t)\ge p(t)+L .
\end{gathered}
```

[One successful observation](../ThreeBody/SpaceFlyoutDichotomy.lean#L40), [success at some nonnegative integer](../ThreeBody/SpaceFlyoutDichotomy.lean#L54) and [success at all sufficiently late times](../ThreeBody/SpaceFlyoutDichotomy.lean#L46) are equivalent to the outcome above. One may use any larger $`L`$ too. For the example on the line, $`E=-(2/3+2/47+2/49)`$. Taking $`L=4`$ gives $`p(0)=16`$ and $`v^2=5/8`$.

### Why it works at a collision

At negative energy [at least one pair](../ThreeBody/SpaceFlyoutShort.lean) is at most $`L`$ apart. If $`d>L`$, that pair must be B and C. On the positive part of the gap, $`p=\rho-2L`$. The [outer vector has a velocity and acceleration](../ThreeBody/SpaceFlyoutSpectator.lean#L72) even when $`r=0`$. The proof [bounds the inward acceleration](../ThreeBody/SpaceFlyoutConvex.lean#L76) by $`\Gamma/p^2`$. While the motion is outward the quantity $`\dot\rho^2-2\Gamma/p`$ cannot decrease. This [prevents a first turnaround](../ThreeBody/SpaceFlyoutScalar.lean#L92) and excludes a finite end in triple collapse.

### Four polynomial comparisons

The program [checks the energy sign separately](../ThreeBody/SpaceFlyoutInspect.lean#L27). For the canonical $`L=w/(-E)`$ put $`h=-E`$, $`m=b+c`$, $`Y=mz`$, $`V=Y\cdot Y`$, $`D=Y\cdot Y'`$. [The four comparisons](../ThreeBody/SpaceFlyoutFour.lean#L25) are

```math
\begin{aligned}
w^2 &< h^2 AB^2, & w^2 &< h^2 AC^2, \\[3pt]
0 &< D, & \bigl(2m(wD^2+\Gamma m^2 Vh)\bigr)^2 &< (hD^2)^2V .
\end{aligned}
```

[The equivalence](../ThreeBody/SpaceFlyoutReading.lean#L51) uses the derivative of the combined vector $`Y`$. At an inner collision the individual velocities can be singular. [The regularized formula](../ThreeBody/SpaceFlyoutContactRead.lean#L61) still supplies this combined velocity. The proof of [eventual detection](../ThreeBody/SpaceFlyoutInspect.lean#L50) allows an ordinary observation between contacts.

## A check using positions at two times

Put $`H(t)=\max(p(t),0)^{3/2}`$ and $`C=\tfrac32\sqrt{2\Gamma}`$. For the same fixed negative energy, escape of A is also equivalent to [the existence of two times](../ThreeBody/SpaceFlyoutDichotomy.lean#L61) $`s<t`$ in the motion such that

```math
H(t)>H(s)+C(t-s).
```

If this escape never occurs, [the following upper bound](../ThreeBody/SpaceFlyoutDichotomy.lean#L76) holds on **every** interval of the motion, even at binary collisions.

```math
(d(t)-3L)^3\le \bigl(H(s)+C(t-s)\bigr)^2 .
```

This separates linear departure from growth on the scale of $`t^{2/3}`$ or slower. The bound leaves open slower escape, repeated returns and bounded motion. It refers to the designated body A.

[Two diameter measurements](Bounded.md#two-measurements-without-naming-the-escaping-body) can also prove escape if the observations do not identify which body is leaving. The [sharper test for one observation](Work.md) works even in some cases where the departing body starts in the closest pair.

## Prior work and scope

[Griffith, section 2](https://doi.org/10.1017/S007418090007056X) gives earlier sufficient escape conditions. [Hietarinta and Mikkola](https://arxiv.org/pdf/chao-dyn/9304001#page=11) study escape and binary outcomes on a line. The exponent $`2/3`$ is classical. See the [Marchal–Saari alternative, theorem 1.3](https://link.springer.com/content/pdf/10.1007/s00222-024-01289-7.pdf#page=3) for forward motions. The comparison here concerns the explicit finite-interval inequality, the treatment of contacts and the connection to an executable search. No priority claim follows from Lean verification.

## Reproduction

After [installing the dependencies](Verification.md#run-from-source), run

```sh
lake build ThreeBody.SpaceFlyoutHitReports ThreeBody.SpatialKeplerExample ThreeBody.SpaceFlyoutPartition
lake env lean --run RunEscape.lean --contacts checks/examples/line.txt launch 32
lake env lean --run RunEscape.lean checks/examples/line.txt search 2
lake env lean --run RunEscape.lean --contacts checks/examples/contacts.txt search 0
lake env lean --run RunEscape.lean --contacts examples
```

The [collinear launch](../checks/examples/line.txt) gives `escape (BC collisions allowed)` and the default search gives `inconclusive`. The [two other launches](../checks/examples/contacts.txt) both pass the contact-permitting search. The last command checks 21 interpreted examples. The [input format and search controls](Detector.md#supply-another-system) are shared.

To replay the theorem including its dependencies in a fresh kernel, run

```sh
lake env leanchecker --fresh ThreeBody.SpaceFlyoutHitReports
```

[General proof index](AuditAsymptote.md) · [Example proof index](AuditRecurrent.md)
