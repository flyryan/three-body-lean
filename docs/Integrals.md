# Infinitely many near misses at fixed energy and angular momentum

[Three dimensions](../ThreeBody/SpatialAverageLevels.lean#L50) · [A plane](../ThreeBody/SpatialAverageLevels.lean#L30) · [How fast the distances shrink](GapScale.md) · [Proof index](AuditIntegrals.md)

Choose the three masses, their total energy and how far away the escaping body should start. The proof finds ways for two bodies to pass closer and closer **forever**, without any collision. This works even when you also choose the total angular momentum.

The [simplest example](NearMisses.md) uses equal masses and motion in a plane. Here the masses may be unequal. The energy can be positive, zero or negative. We measure energy and angular momentum about the center of mass. The gravitational constant and all three masses must be positive.

## What can be specified

| Motion | What you can choose | What Lean proves |
| --- | --- | --- |
| [In a plane](../ThreeBody/SpatialAverageLevels.lean#L30) | Any signed total angular momentum | Either sense of rotation works. The starting triangle has positive area. |
| [Zero angular momentum](../ThreeBody/SpatialAverageLevels.lean#L39) | Any energy | The angular momenta of the pair and the outer motion cancel. The pair keeps missing even with total angular momentum zero. |
| [In three dimensions](../ThreeBody/SpatialAverageLevels.lean#L50) | Any **positive** magnitude of total angular momentum | The third body starts with a component of relative velocity out of the plane of the triangle. Its position [leaves the plane immediately](../ThreeBody/SpatialAverageDeparture.lean#L24). |

The sign of planar angular momentum refers to the chosen normal. In space the theorem fixes the magnitude. [Zero magnitude is impossible](../ThreeBody/SpaceFlyoutSlopeLevel.lean#L33) with this out-of-plane launch, since one component of total angular momentum measures the out-of-plane velocity times the area of the triangle and a mass factor.

For each choice there **exist** positions and velocities with the following properties. The proof lets us choose a [sufficiently small starting gap](GapScale.md) for the pair as well. It does not take an arbitrary set of six position and velocity vectors and decide what they do.

## What happens at every future time

Let $`A`$ escape from the pair $`B,C`$. Call the initial distance between B and C $`s`$ and their distance at time $`t`$, $`r(t)`$. Pick any initial clearance $`h>0`$. [The physical statement](../ThreeBody/SpaceFlyoutSlopeApproach.lean#L34) gives some $`v>0`$ such that, for every $`t\ge0`$,

```math
\begin{gathered}
\min\{\|A(t)-B(t)\|,\|A(t)-C(t)\|\}\ge h+vt,\\[5pt]
0 < r(t)<2s.
\end{gathered}
```

All three bodies follow Newton’s equations throughout this time. For every positive tolerance and every date, there is [a later strict local minimum](../ThreeBody/SpatialAverageDeparture.lean#L43) with the pair closer than that tolerance. The [greatest lower bound](../ThreeBody/SpatialAverageDeparture.lean#L57) on each future interval extending to infinity is zero. No pass attains it.

For a constant $`D>0`$, [Lean proves both limits](../ThreeBody/SpatialAverageSpatial.lean#L35) below.

```math
\begin{gathered}
t^4 r(t)\longrightarrow D
\quad\text{along the local minima},\\[5pt]
\liminf_{t\to\infty}t^4 r(t)=D.
\end{gathered}
```

The [angle and the size of the limiting orbit](Torque.md) give the value of $`D`$. The [initial gap](GapScale.md) gives upper and lower bounds. These are long-run statements. They do not predict the precision needed to aim a physical experiment.

When total angular momentum is nonzero the motion extends to all real times under the [binary continuation rule](Spatial.md). The guarantee that no two bodies touch starts at time zero. The proof allows a binary collision in the past.

## How the proof chooses the velocities

**Set up the triangle.** Put the pair on the first coordinate axis, with its center of mass at the origin. Place A far away on the ray through $`(3,4,0)`$. [The initial data](../ThreeBody/SpaceFlyoutSlopeGeometry.lean#L67) have adjustable velocities perpendicular to the pair’s initial displacement. Changing how fast A moves outward [sets the energy](../ThreeBody/SpaceFlyoutSlopeEnergy.lean). Small changes in its sideways motion [set the total angular momentum in a plane](../ThreeBody/SpaceFlyoutSlopePlane.lean#L76) or [its magnitude in space](../ThreeBody/SpaceFlyoutSlopeMagnitude.lean#L76).

**Aim the pair.** To get infinitely close, its angular momentum must tend to zero. In a plane one number must be tuned. In space we adjust two components. The crucial fact is that the [limiting angular momentum varies continuously](../ThreeBody/SpaceFlyoutShootImage.lean#L38) over a whole disk of trial velocities. Some trials could pass through a collision. The proof uses the regularized motion to keep continuity through those trials.

On the boundary of that disk, the change due to the departing body is too small to undo one full turn of the two selected components around zero. A continuous map on the disk with this behavior [must hit zero](../ThreeBody/SpaceFlyoutShootDisk.lean#L57). [The third component also vanishes](../ThreeBody/SpaceFlyoutSlopeZero.lean#L38) because angular momentum is perpendicular to the eccentricity vector and the latter stays close to a known direction.

**Exclude every collision.** A [bound on all future changes](../ThreeBody/SpaceFlyoutSlopeBudget.lean#L36) and the direction of the force keep one component of the pair’s angular momentum [strictly negative at every finite time](../ThreeBody/SpaceFlyoutSlopeMiss.lean#L44). A collision would require it to vanish. The [angle estimate](../ThreeBody/SpaceFlyoutSlopeMiss.lean#L69) then ensures a strictly positive distance constant.

## What to check

This arbitrary-mass construction leaves the exact tuned velocity implicit. The [equal-mass calculation](Tuning.md) gives a unique, computable launch for one particular geometry. For the history of the question, see [Chazy and Lévy](NearMisses.md#historical-scope). A useful comparison would check exactly which quantities earlier proofs allow a reader to fix simultaneously and how they handle earlier contacts.

```sh
lake build ThreeBody.SpatialAverageSmall
lake env leanchecker --fresh ThreeBody.SpatialAverageSmall
```

[Full verification guide](Verification.md) · [The list of audited declarations](AuditIntegrals.md)
