# A triangle that lines up while every side gets longer

[Project](../README.md) · [Example in Lean](../ThreeBody/GrowingMotion.lean#L66) · [General theorem](../ThreeBody/InitialLineup.lean#L28) · [Proof index](ProofIndex.md#19-first-lineups-from-moving-starts) · [Numerical check](../checks/verify_expanding.py)

A triangle can get flatter as it grows. Here is an example under Newton’s law of gravity. At the start all three sides get longer and the area increases. Then the area falls to zero. **Every pair keeps moving farther apart right up to that instant.**

## The example

Take the gravitational constant to be 1. Positions and velocities have horizontal and vertical components.

| Body | Mass | Position | Velocity |
|---|---:|---:|---:|
| 1 | 3 | (16, 12) | (35, −12) |
| 2 | 2 | (0, 0) | (0, 0) |
| 3 | 1 | (51, 0) | (102, 0) |

[Lean proves](../ThreeBody/GrowingMotion.lean#L66) that these starting data give a first lineup with **body 1 in the middle**, all three bodies still distinct, at a time

```math
\frac{1199}{1200} < T<1 .
```

The sides start at [20, 51 and 37](../ThreeBody/GrowingExample.lean#L27) for pairs 1–2, 2–3 and 1–3. [Each distance increases strictly on the entire closed interval](../ThreeBody/GrowingMotion.lean#L42). The [initial rate of change of the area](../ThreeBody/GrowingLineup.lean#L59) is positive. The proof uses six times the ordinary area, which starts at 1,836 and has initial derivative 1,836.

### Why does the warning work?

Think of the line from body 2 to body 3 as the base. The base starts at 51 and grows at 102 length units per unit time. Body 1 starts 12 units above the base and is descending at 12 units per unit time. Divide each rate by its starting length and you get 2 and −1. The area grows at first because the base grows fast enough to compensate for the falling height.

Gravity forces the second rate down so fast that the triangle [must flatten before time 1](../ThreeBody/GrowingLineup.lean#L37). This prediction works for any positive value of the gravitational constant with the same positions, velocities and masses. With the value 1 the energy is [positive](../ThreeBody/GrowingExample.lean#L62). With [another exact choice](../ThreeBody/GrowingExample.lean#L65) it is zero. The sharper time window and the claim about all three distances use the value 1.

### How close to time 1?

Imagine turning gravity off. Body 1 would reach the horizontal axis at time 1, between the other two. To bring gravity back into the calculation, draw a small disk of radius 1/200 around each predicted position.

1. As long as each body stays in its disk, the [pair distances](../ThreeBody/GrowingTube.lean#L46) are at least 19, 50 and 36. [Every acceleration](../ThreeBody/GrowingTube.lean#L65) has magnitude at most 1/100.
2. Twice integrating that bound gives a displacement from the straight path of at most $`t^2/200`$. That is too small to reach the edge of a disk before time 1. This [rules out a first exit](../ThreeBody/CoastTube.lean#L46) all the way through the lineup.
3. [The horizontal order](../ThreeBody/GrowingOrder.lean#L58) stays 2, 1, 3. At a lineup, body 1’s height has to lie between the heights of bodies 2 and 3. Both are within 1/200 of zero. Body 1 is within 1/200 of $`12(1-T)`$, so $`12(1-T)<1/100`$.

[Bounds on the velocities](../ThreeBody/GrowingVelocity.lean) also keep each separation vector pointed less than a right angle away from the relative velocity. This proves the distances keep increasing.

### Numerical check

Run `python3 checks/verify_expanding.py` from the repository root. A separate calculation integrates the three Cartesian equations of motion with 512 and 1,024 steps per unit time. Both runs estimate a lineup near **0.999906814**. The horizontal coordinates are approximately 0.00196, 50.99566 and 152.98980, in the predicted order. The decimal places come from simulation. Lean proves the interval above without using the simulation.

## What works for other starting data?

Start with any noncollinear triangle of three positive masses. Specify all three velocity vectors. The angular momenta about the center of mass must cancel. The center itself can drift. These [assumptions](../ThreeBody/FreeMotion.lean#L21) work in the plane and in space.

* **Negative energy.** There is a [unique motion up to a first lineup](../ThreeBody/InitialLineup.lean#L28). The [time limit](LineupTime.md) depends only on the masses and the energy. Positions extend continuously to the lineup even if two bodies collide or all three meet. Velocities are required only before that instant.
* **Any energy.** [Exactly one of two things happens](../ThreeBody/GlobalEscape.lean#L64). There is a first lineup in finite time, or the same motion stays noncollinear for every positive time. The second possibility requires [nonnegative energy](../ThreeBody/GlobalEscape.lean#L37).
* **Sensitivity.** If the first lineup occurs in finite time, small perturbations of the initial positions and velocities preserving zero angular momentum also [lead to a finite lineup](../ThreeBody/ImpactTime.lean#L33). Both [the time](../ThreeBody/ImpactTime.lean#L38) and [the terminal positions](../ThreeBody/ImpactContinuity.lean#L26) depend continuously on the input. A collision can turn into a near miss. For a reference motion with no lineup, nearby initial data cannot produce lineups in [any fixed finite time window](../ThreeBody/ImpactTime.lean#L47) once they are close enough.

## A warning that can be checked before a collision

Write the current positions as $`q_1,q_2,q_3`$. Form a vector along the base and one from that pair’s center of mass to the remaining body, multiplied by the pair’s mass.

```math
x=q_3-q_2,\qquad
y=(m_2+m_3)(q_1-q_2)-m_3 x .
```

Use the same formulas on velocities to get $`\dot x`$ and $`\dot y`$. As long as the bodies form a triangle, [resolve these vectors](../ThreeBody/JacobiRates.lean#L41) in the two directions $`x,y`$.

```math
\dot x=A x+B y,\qquad
\dot y=D x+C y .
```

The numbers $`A,C`$ measure rates along these two directions. For a general triangle they can differ from the fractional rates of change of the lengths because the directions need not be perpendicular. With zero angular momentum [each rate has derivative strictly below minus its square](../ThreeBody/TriangleDeadline.lean).

* If either is zero or negative at the start, [a lineup is certain](../ThreeBody/LineSignal.lean#L52).
* If one has a negative value $`a`$ at time $`t`$, the first lineup occurs [before](../ThreeBody/ScalarDeadline.lean#L54) $`t+1/|a|`$.
* Pick a time tolerance $`\delta>0`$. A finite first lineup occurs **if and only if** some regular, noncollinear prefix ends with $`A<-1/\delta`$ or $`C<-1/\delta`$. When that happens, [the remaining time is less than the tolerance](../ThreeBody/SignalWindow.lean#L46).

The reverse direction matters. The triangle’s squared area changes at a relative rate of $`2(A+C)`$. If the two rates had a common finite lower bound, the area could only decay as fast as an exponential. [It could never reach zero in finite time](../ThreeBody/LineWarning.lean).

## How much farther can they move?

The same warning gives a bound on the final positions. Let $`I_0`$ be the initial moment of inertia about the center of mass, $`J_0`$ half its time derivative, $`E`$ the relative energy, $`M`$ the total mass, $`U`$ the center velocity and $`m_{\min}`$ the lightest mass. Write the two mass-weighted relative position columns as $`X`$. At time zero, $`\dot X=XR`$ with $`R`$ a symmetric two-by-two matrix. The [coordinate definitions](../ThreeBody/Coordinates.lean#L93) fix the basis used for this estimate.

After a warning at $`t`$ with tolerance $`\delta`$, set $`S=t+\delta`$. Use the [starting data](../ThreeBody/FlightAllowance.lean#L16) to calculate

```math
\begin{aligned}
c &= |R_{11}|+|R_{12}|+|R_{22}|+1/S, \\[3pt]
B &= 2\big(c(1+cS)I_0+|E|S-J_0\big)+M\lVert U\rVert^2 S .
\end{aligned}
```

[Each body’s final position](../ThreeBody/ImpactPositions.lean#L51) satisfies

```math
m_{\min}\lVert q_i(T)-q_i(t)\rVert^2\le \delta B .
```

The proof bounds [the size of the system](../ThreeBody/SizeCeiling.lean), then the [accumulated kinetic energy](../ThreeBody/KineticCeiling.lean). These bounds force [a position limit](../ThreeBody/TravelLimit.lean#L40) at any finite endpoint. If the limiting positions still formed a triangle, the [solution could continue](../ThreeBody/TravelContact.lean#L56). Hence a finite maximal interval of noncollinearity ends at a lineup.

## What remains open here?

The warning uses the exact state at an observation time. Using a numerical trajectory requires a separate error estimate for the motion up to that observation. Waiting for a warning gives no stopping rule when the motion stays triangular forever. And a first lineup can be an ordinary crossing of a line, a collision of two bodies or a total collapse. The general theorem does not decide which of the three will happen from the initial velocities.
