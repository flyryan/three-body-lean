# Which point on the orbit?

[Main proof](../ThreeBody/SpatialKeplerRecognition.lean#L47) · [Starting data](Detector.md) · [Two checked examples](../Orbits.lean) · [Proof index](AuditAsymptote.md)

Imagine taking a picture of the two remaining bodies at noon every day. Knowing the shape of their ellipse tells you where they *could* be in each picture. You also need their timing to know where they *will* be.

**When the pair stays between two positive distances and the third body escapes at least linearly, there is exactly one periodic two-body motion that the pair approaches, with the clocks synchronized.** The error in both relative position and relative velocity eventually stays below a constant times $`1/t^2`$. Doubling the time divides that upper bound by four. The actual error can rise and fall between observations.

If the lower distance bound is absent, the [full classification](Radial.md) includes a straight-line limit. The actual pair can collide repeatedly or [miss every time](NearMisses.md). The [torque formula](Torque.md) applies to both kinds of limiting motion. A [separate estimate](SlowPair.md) covers the case where the departing body’s speed relative to the pair tends to zero.

[Lean proves this for both right triangles](../Orbits.lean), including all the starting positions and velocities in their verified ranges. Each launch can have its own limiting orbit and its own error constants. The proof establishes existence and uniqueness. Calculating a certified numerical phase and error constant for a particular launch is a separate task.

[The system’s size over time](EnergyRecord.md) determines the limiting separation of the pair in both triangles, including its timing. Only a factor depending on the pair’s masses is needed to recover the distance in the original units.

The [relative speeds](Speeds.md) of all three pairs keep changing. Every sufficiently late interval of one limiting period contains all the speeds from 4 to 19 for each pair in the first triangle and 5 to 50 in the second.

For both triangles [one of the long distances keeps reversing direction](Reversals.md). The limiting ellipse determines which rates of change can settle down.

## When the result applies

Call the escaping body A and the pair B and C. Start at three distinct points with any velocities and any positive masses and gravitational constant. Use the [maximal motion](Spatial.md) with its stated rule for binary collisions. The following descriptions are [equivalent](../ThreeBody/SpatialKeplerRecognition.lean#L58).

1. At every sufficiently late time, the distance from A to the center of mass of B and C is at least a positive constant times time. The distance from B to C stays between two fixed positive numbers.
2. At every sufficiently late time the motion exists. The velocity of A relative to the center of mass of B and C tends to a nonzero vector. The vector from B to C approaches a [periodic, collision-free two-body solution](../ThreeBody/SpatialKeplerLaw.lean#L21) in position at the same physical time.

For rational data these are also equivalent to [success at some finite stage](../ThreeBody/SpatialKeplerRecognition.lean#L62) of the [default search](Detector.md). We do not know a stopping time that works for all inputs. [Two other modes](Bounded.md) allow the pair to collide arbitrarily late, so success there alone cannot give a collision-free limiting orbit.

## What the estimates say

Write $`x=q_C-q_B`$, $`y=x'`$ and $`z=q_A-(m_B q_B+m_C q_C)/(m_B+m_C)`$. Put $`\mu=G(m_B+m_C)`$. There are a vector $`U\ne0`$, a number $`K>0`$ and a periodic function $`X`$ with

```math
\begin{gathered}
X''=-\mu\,\frac{X}{\lVert X\rVert^3},\\[5pt]
\lVert X(t)\rVert>0,\qquad X(t+2\pi\mu/K^3)=X(t).
\end{gathered}
```

| Quantity | Approximation | Bound on the error |
| --- | --- | --- |
| Velocity $`z'`$ of A relative to the pair | $`U`$ | $`O(t^{-1})`$ |
| Specific energy $`\lVert y\rVert^2/2-\mu/\lVert x\rVert`$ | $`-K^2/2`$ | $`O(t^{-3})`$ |
| Relative position $`x(t)`$ | $`X(t)`$ | $`O(t^{-2})`$ |
| Relative velocity $`y(t)`$ | $`X'(t)`$ | $`O(t^{-2})`$ |

The [rate definition](../ThreeBody/SpatialKeplerDecay.lean) uses the Euclidean norm and bounds the error for **all** sufficiently large real times. See [the combined conclusion](../ThreeBody/SpatialKeplerRecognition.lean#L41) and [the two-body part](../ThreeBody/SpatialKeplerResolution.lean#L33). The [two-unit estimate](Ellipse.md) for the 3–4–5 triangle addresses a different question. It bounds how closely each late two-unit stretch covers the entire limiting ellipse.

## How the proof keeps time

The force from A pulls on both members of the pair. Its effect on their *relative* motion falls as $`1/t^3`$. A direct integration would allow an energy error of order $`1/t^2`$. [Accounting for the varying gravitational potential](PairEnergy.md) improves that to $`1/t^3`$. That extra power matters because even a tiny error in orbital speed can accumulate over many turns.

### A coordinate system that also works for circles

Put $`r=\lVert x\rVert`$ and $`k=\sqrt{2\mu/r-\lVert y\rVert^2}`$ at a late time. Then $`k=K+O(t^{-3})`$. Form two [four-dimensional vectors](../ThreeBody/SpatialKeplerFrame.lean#L22), each with three spatial coordinates and one extra number.

```math
\begin{aligned}
(A,p)&=\left(\frac{x}{r}-\frac{x\cdot y}{\mu}y,\ \frac{k(x\cdot y)}{\mu}\right),\\[3pt]
(B,q)&=\left(\frac{kr}{\mu}y,\ 1-\frac{k^2r}{\mu}\right).
\end{aligned}
```

They are perpendicular unit vectors. Their last coordinates satisfy

```math
p^2+q^2+\left(\frac{k\lVert x\times y\rVert}{\mu}\right)^2=1.
```

The [angular momentum estimate](../ThreeBody/SpatialKeplerElements.lean#L69) keeps $`p^2+q^2`$ uniformly below one. The proof needs no positive lower bound on this sum. No step divides by eccentricity or chooses a direction of closest approach.

### Removing the fast rotation

Set $`\nu=K^3/\mu`$ and $`\theta(t)=\nu t+p(t)`$. [The derivative equations](../ThreeBody/SpatialKeplerPerturbation.lean#L51) give a rotation rate $`k/r`$ for the pair of four-dimensional vectors, up to $`O(t^{-3})`$. Also $`p'=(k/r)q+O(t^{-3})`$. The definition of $`q`$ gives $`(k/r)(1-q)=k^3/\mu`$. Thus $`\theta'=k/r+O(t^{-3})`$.

Rotate the two vectors back by $`\theta`$. What remains has an integrable derivative of order $`t^{-3}`$. [The resulting fixed vectors](../ThreeBody/SpatialKeplerAlignment.lean#L32) approximate that rotating frame to order $`t^{-2}`$.

### Restoring physical time

Rotate the fixed vectors forward by an angle $`u`$ and call the two resulting vectors $`(F(u),P(u))`$ and $`(H(u),Q(u))`$. The first is cosine times the first fixed vector plus sine times the second. The second is its derivative. Write $`D(u)=1-Q(u)`$. For each physical time solve

```math
u-P(u)=\nu t .
```

The left side has derivative $`D(u)`$ bounded below by a positive constant. It [takes every real value](../ThreeBody/SpatialKeplerMean.lean#L60). Its [inverse error bound](../ThreeBody/SpatialKeplerMean.lean#L76) gives $`u-\theta(t)=O(t^{-2})`$. This is the [phase estimate](../ThreeBody/SpatialKeplerPhase.lean#L51).

The exact motion is

```math
\begin{gathered}
X(t)=\frac{\mu}{K^2}\bigl(D(u)F(u)+P(u)H(u)\bigr),\\[5pt]
X'(t)=\frac{K}{D(u)}H(u).
\end{gathered}
```

Lean checks [the two-body equation and periodicity](../ThreeBody/SpatialKeplerLaw.lean#L49) directly, then [both errors at the same time](../ThreeBody/SpatialKeplerTracking.lean#L22).

### Why the answer is unique

Suppose two periodic positions both approach the actual position. Their difference tends to zero. Shift the second by a period of the first and subtract its original value. The resulting function is periodic and tends to zero, so it vanishes everywhere. Now the two positions share a period and their difference vanishes by the same argument. [The proof](../ThreeBody/SpatialKeplerUnique.lean#L34) requires no relation between the candidate periods. [Differentiation fixes the velocity](../ThreeBody/SpatialKeplerAsymptote.lean#L51).

Conversely, a continuous periodic orbit avoiding zero has a positive minimum radius and a finite maximum. [A position error tending to zero](../ThreeBody/SpatialKeplerAsymptote.lean#L32) preserves these bounds with some slack. [Projecting the outer velocity onto its limiting direction](../ThreeBody/SpatialKeplerLinear.lean) gives the required linear growth.

## Prior work and scope

[Chazy, 1922, pp. 80–82](https://www.numdam.org/item/ASENS_1922_3_39__29_0.pdf#page=53) studies limiting orbital elements and rates. His calculation on page 80 assumes a limiting eccentricity different from zero and one. [A separate Burrau submission](https://github.com/lefttosolve2/open-math-agents/pull/285602) addresses timing for the 3–4–5 release. The points to compare here are the precise hypotheses, the treatment of circles, the position and velocity estimates in physical time and the equivalence to a verified search. Priority remains open.

## Reproduction

[Install the dependencies](Verification.md#run-from-source), then run

```sh
lake build ThreeBody.SpatialKeplerRecognition
lake env leanchecker --fresh ThreeBody.SpatialKeplerRecognition
```

This includes [a direct example](../ThreeBody/SpatialKeplerRecognition.lean#L74). To check the two right triangles as well, first complete the [3–4–5](Kernel.md#reproduction) and [36–77–85](RightTriangle.md#reproduction) builds. Use a new output directory.

```sh
lake build ThreeBody.SpatialPassageFirst ThreeBody.SpatialPassageSecond
lake env .local/proof-env/bin/python -B checks/series/observations.py --orbits .local/burrau-proof .local/right-proof .local/orbits
lake env sh -c 'LEAN_PATH="$PWD/.local/orbits:$PWD/.local/burrau-proof:$PWD/.local/right-proof:$LEAN_PATH" leanchecker --verbose --fresh Orbits'
```

The [driver](../checks/series/observations.py) checks and replays [four observation statements](../Observations.lean) and [twelve orbit, speed and distance statements](../Orbits.lean). These include the two families of perturbed launches. The last command replays the combined result and its dependencies in a fresh kernel.
