# Can one body escape while the other two keep colliding?

[Run three examples](#reproduction) · [The search theorem](../ThreeBody/SpaceFlyoutPartition.lean#L119) · [Two measurements](#two-measurements-without-naming-the-escaping-body) · [Lean audit](AuditWork.md)

**Yes, at negative, zero and positive energy.** Put three equal masses on a line. B and C start at rest one unit apart. A starts 24 units to the right of their midpoint. In the units below, A can leave at any speed from 2/3 upwards. No matter how far A has gone, the other two bodies will meet again within the next 3.75 time units.

Lean proves this for [every real starting speed in that range](../ThreeBody/SpaceFlyoutEverySpeed.lean#L77). It also verifies an [automatic search](../ThreeBody/SpaceFlyoutPartition.lean#L119) for the underlying escape pattern for arbitrary positive masses and three-dimensional starting data. The result says the pair stays within a fixed distance. Whether the pair collides requires further information.

## What a successful search tells you

In all three modes the program follows the [same rule for binary collisions](Spatial.md). Use positive masses and gravity. Give each body a position and a velocity. The three positions must be distinct. These are statements about **whether any finite search stage succeeds**. A chosen budget can run out before that happens.

| Mode | Question | Information about B and C |
| --- | --- | --- |
| [Default](Detector.md) | Does A leave at least linearly while B and C eventually stay between fixed positive distances? | The pair eventually avoids collision and [approaches a specific periodic orbit](Kepler.md). |
| [`--contacts`](Ejection.md) | Is the total energy negative and does A leave at least linearly? | At negative energy this already forces B and C to stay bounded. |
| [`--bounded`](../RunEscape.lean) | Does A leave at least linearly while B and C stay bounded, at any energy? | [One repeating motion](Radial.md) tracks their relative position, even if they collide infinitely often. |

More precisely, the [bounded-pair outcome](../ThreeBody/SpaceFlyoutRay.lean#L23) means that from some time onward the solution exists and there are constants $`c_0,B>0`$ such that

```math
\min(AB(t),AC(t))\ge c_0t,\qquad BC(t)\le B.
```

For [negative energy](../ThreeBody/SpaceFlyoutBounded.lean#L54) the first inequality on a complete future already implies the second. At [zero or positive energy](../ThreeBody/SpaceFlyoutBounded.lean#L50) the converse holds. If the solution exists for all future times and B and C stay bounded, A must leave at least linearly. All energy signs here refer to the center-of-mass frame.

A bounded pair can [collide repeatedly](Radial.md) or [miss every time by shrinking distances](NearMisses.md). The same search can succeed in either case.

## Reproduction

After installing [Lean and the dependencies](Verification.md), run from the repository root

```sh
lake build ThreeBody.SpatialKeplerExample ThreeBody.SpaceFlyoutEverySpeed
lake env lean --run RunEscape.lean --bounded checks/examples/bounded.txt launch 32
lake env lean --run RunEscape.lean --bounded checks/examples/bounded.txt search 1
lake env lean --run RunEscape.lean --bounded examples
```

In the [input file](../checks/examples/bounded.txt) each mass is one and $`G=2303/7485`$. The positions on the line are $`24,-1/2,1/2`$. Only A moves at launch. For speed $`k`$ the energy is $`(k^2-1)/3`$.

| Speed | Energy | `--bounded` at launch | `--contacts` at launch | Default at launch |
| --- | --- | --- | --- | --- |
| 2/3 | −5/27 | Escape | Escape | Inconclusive |
| 1 | 0 | Escape | Inconclusive | Inconclusive |
| 2 | 1 | Escape | Inconclusive | Inconclusive |

The table uses precision 32 for `--bounded` and 96 for the other two modes. [Lean’s kernel evaluates the three bounded-pair launches](../ThreeBody/SpaceFlyoutLiterals.lean#L63) at precision 32. The command-line results and the 30 built-in examples are separate interpreter runs. The [theorem for the whole family](../ThreeBody/SpaceFlyoutEverySpeed.lean#L51) also explains why adding more stages will never change the inconclusive entries in this table. In general, an inconclusive run leaves the question open.

For $`k\ge2/3`$, A’s distance from the pair’s midpoint is at least $`24+0.9kt`$ and the pair stays less than $`201/200`$ apart. The proof applies to [observations at the collisions themselves](../ThreeBody/SpaceFlyoutEverySpeed.lean#L60). It does not evaluate an infinite velocity at contact.

## What the search measures

Let $`r=BC`$ and let $`R`$ be A’s distance from the center of mass of B and C. Write $`u=\dot R`$. For masses $`a,b,c`$ define

```math
\begin{gathered}
M=a+b+c,\qquad \mu=\frac{a(b+c)}{M},\\[5pt]
\Gamma=GM,\qquad W=G(ab+bc+ca).
\end{gathered}
```

The [observation test](../ThreeBody/SpaceFlyoutReadingAny.lean#L23) is

```math
\begin{gathered}
2r < R,\qquad u>0,\qquad u^2R>4\Gamma,\\[5pt]
(\mu u^2-2E)R>4W.
\end{gathered}
```

The last comparison leaves enough energy in the outward motion to prevent the other two bodies from separating indefinitely. To see why it is separate from the speed comparison, imagine launching A very fast while also launching B and C away from each other.

The program [rewrites the four inequalities as five polynomial sign checks](../ThreeBody/SpaceFlyoutFive.lean#L28). It checks the sign of a quantity before squaring it. It only needs the motion of the pair’s center at a collision. The [equivalence to the physical observation](../ThreeBody/SpaceFlyoutFiveInput.lean#L30) and the [regularized evaluation](../ThreeBody/SpaceFlyoutReport.lean) are part of the proof.

The observation is [sufficient at any time](../ThreeBody/SpaceFlyoutReadingAny.lean#L55). Conversely, on every escape of this kind the inequalities hold [at every sufficiently late time](../ThreeBody/SpaceFlyoutBounded.lean#L34). Even observations at integer physical times suffice in principle. The program samples the [series argument](Detector.md#how-a-finite-search-can-be-complete-for-this-outcome) and increases the precision. This lets it recognize every positive case eventually, with no promised practical limit on the work. A [sharper one-observation test](Work.md) can succeed earlier. The `--bounded` program uses the five polynomial signs.

## Two measurements without naming the escaping body

Suppose you can measure only the largest distance between any two bodies. Call it $`D(t)`$. At negative energy, [a sufficiently large increase in this distance proves that somebody escapes](../ThreeBody/SpaceFlyoutTwoReadings.lean#L73). The farthest pair can change between measurements. You do not need to see a velocity or decide which body will leave.

Take two times $`s<t`$ on the trajectory. Use positive rational bounds

* $`n\ge GM`$ and $`L\ge W/(-E)`$ from the masses, gravity and energy,
* $`A\ge D(s)`$ and $`B\le D(t)`$ from the two measurements,
* $`U\ge t-s`$ for the elapsed time.

Compute

```math
x=\max(0,A-2L)^3,\quad y=\frac92 nU^2,\quad z=(B-3L)^3.
```

If $`z-x-y>0`$ and $`(z-x-y)^2>4xy`$, [one body escapes at least linearly](../ThreeBody/SpaceFlyoutSizeCheck.lean#L39). Without such an escape, the diameter has an explicit upper bound growing like $`t^{2/3}`$. In the other direction, linear escape eventually passes the test even [with fixed absolute errors](../ThreeBody/SpaceFlyoutResolution.lean#L69) in later integer-time readings and elapsed time.

**A checked example.** Take the [unit-gravity launch](Ejection.md#infinitely-many-collisions) with A at 24 moving at speed one. The initial diameter is at most 25. At any time between 31 and 33 the diameter is at least 47. [Lean verifies these physical bounds and the arithmetic](../ThreeBody/SpaceFlyoutSizeData.lean#L60) with $`n=13/4`$, $`L=17/4`$ and $`U=33`$. Replacing 47 by 46 [makes this test inconclusive](../ThreeBody/SpaceFlyoutSizeCheck.lean#L52).

[Earlier escape results](References.md#conditions-for-escape) already give the classical growth exponent. The two-measurement proof here includes a finite-time threshold, conservative rounding and binary collisions.
