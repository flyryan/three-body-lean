# A periodic orbit even when the escaper slows to zero

[Prediction theorem](../ThreeBody/SpaceFlyoutCoulombOrbitPrediction.lean#L79) · [Seven types of final motion](FinalMotion.md) · [Weighing the bodies](Weigh.md) · [Audit](AuditSlowPair.md)

One body moves farther and farther from the other two, but its speed relative to their center of mass tends to zero. The other two stay a bounded distance apart. The departing body keeps pulling on them. Could that pull keep changing the timing of their orbit forever?

**There is a single periodic motion that gets their relative position right to an error tending to zero, with no more adjustments to the clock.** The prediction holds even if the pair has arbitrarily close passes or actual collisions. The same proof also covers a positive limiting escape speed.

## What the statement means

Label the departing body A and the other two B and C. Write $`x(t)=q_C(t)-q_B(t)`$. Assume Newtonian gravity, three positive masses, a complete future and the [specified continuation](Spatial.md) through any binary collision. The outer distance is the distance from A to the center of mass of B and C.

* **Zero limiting speed.** In a [parabolic–elliptic final motion](FinalMotion.md#the-seven-outcomes) the outer distance grows like $`t^{2/3}`$ and the outer velocity tends to zero. The detailed [classification](../ThreeBody/SpaceFlyoutCoulombReport.lean#L82) supplies the [outer limits](../ThreeBody/SpaceFlyoutCoulombReport.lean#L73) and negative energy used in the theorem.
* **Positive limiting speed.** The pair is bounded and both long distances eventually exceed a positive multiple of time. [These hypotheses](../ThreeBody/SpaceFlyoutCoulombOuterRoom.lean#L61) give a limiting outer velocity $`W\ne0`$.

There is [exactly one continuous periodic vector function](../ThreeBody/SpaceFlyoutCoulombOrbitPrediction.lean#L72) $`X`$ such that

```math
\lim_{t\to\infty}\|x(t)-X(t)\|=0.
```

This fixes the timing as well as the shape and orientation of the limiting orbit. The actual path can keep changing slightly on every cycle. The theorem gives [two possible forms](../ThreeBody/SpaceFlyoutCoulombOrbitPrediction.lean#L36).

| Limiting relative motion | Eventual error bound |
|---|---|
| Ellipse, including a circle | Both position and velocity errors are at most a constant times $`1/t`$. |
| Straight-line Kepler motion with a repeated collision in the model | Position error is at most a constant times $`t^{-2/3}`$, including near the zeros. |

The constants depend on the motion. The [uniform position estimate](../ThreeBody/SpaceFlyoutCoulombOrbitCusp.lean#L37) bounds the **cube** of the error by $`C/t^2`$. In the straight-line case, an actual orbit can [miss every collision](NearMisses.md) and approach a model that hits zero periodically. Ordinary velocity at a collision is undefined.

For a pair bounded away from collision and a positive limiting escape speed, a [sharper estimate](Kepler.md) gives order $`1/t^2`$ for both position and velocity. Both verified right triangles satisfy those stronger hypotheses.

## What sets the period?

Let $`a,b,c`$ be the masses in order, $`E`$ the conserved energy relative to the center of mass and $`W`$ the limiting velocity of A relative to the pair. Set

```math
\mu=\frac{bc}{b+c},\quad \nu=\frac{a(b+c)}{a+b+c}.
```

The limiting energy per unit reduced mass is

```math
e=\frac{E-\nu\|W\|^2/2}{\mu}.
```

This quantity is negative. The [period](../ThreeBody/SpaceFlyoutCoulombOrbitPrediction.lean#L33) is

```math
T=\frac{2\pi G(b+c)}{(-2e)^{3/2}}.
```

In the zero-speed case $`e=E/\mu`$. The period alone would still leave the position on the orbit at a given time unknown.

## How the proof keeps track of time

The difference between A’s pulls on B and C decreases at least as fast as the inverse cube of the outer distance, with a factor for the pair’s own separation. For the slower escape this is [small enough](../ThreeBody/SpaceFlyoutCoulombTidalLoss.lean#L37) for the accumulated error after time $`t`$ to shrink. A frequency error of order $`1/t`$ could still make the timing drift without bound. The [energy estimate](../ThreeBody/SpaceFlyoutCoulombOrbitScale.lean#L63) controls the scale that fixes the frequency to order $`1/t^2`$.

The proof follows a [set of vector and scalar coordinates](../ThreeBody/SpaceFlyoutCoulombOrbitFrame.lean#L34) that stay finite at contact. It removes the main rotation, [bounds the remaining changes](../ThreeBody/SpaceFlyoutCoulombFrameConvergence.lean#L45) and obtains [a fixed limiting frame and phase](../ThreeBody/SpaceFlyoutCoulombOrbitLimits.lean#L55). Converting back gives the [ellipse estimate](../ThreeBody/SpaceFlyoutCoulombOrbitRegular.lean#L76) or the [straight-line estimate](../ThreeBody/SpaceFlyoutCoulombOrbitCusp.lean#L79).

## Check in Lean

Run `lake build ThreeBody.SpaceFlyoutCoulombOrbitPrediction` from the repository root. Save this as `Inspect.lean` and run `lake env lean Inspect.lean`.

```lean
import ThreeBody.SpaceFlyoutCoulombOrbitPrediction
open ThreeBody.Space.Tidal.LongRange
open ThreeBody.Space.Tidal.LongRange.BinaryEnd
#print Inertia.SlowBinary
#print Profile
#print Prediction
#check of_outcome
#check Ray.prediction
#check Ray.unique
#check parabolic_elliptic
#print axioms parabolic_elliptic
```

The [axiom audit](AuditSlowPair.md) also covers the [inverse question](Weigh.md) of how much of this orbit the moment of inertia reveals.
