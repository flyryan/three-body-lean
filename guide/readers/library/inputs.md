<a name="does-it-matter-how-you-give-the-initial-velocity"></a>

# Computability and representations of initial data

[Index](../INDEX.md) · [Results](../LIMITS.md) · [Verification](../../CHECKING.md)

An algorithm receiving rational approximations with a convergence guarantee need not receive a bound on when the exact value appears. This distinction persists even for rational limits and known conserved quantities.

<a name="can-a-program-always-tell-a-collision-from-a-near-miss"></a>

## [Undecidability from approximating programs](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Names.md)

Delayed appearance of a nonzero transverse velocity encodes the halting problem. The proof concerns programs with rational limits. It leaves explicit fractions outside the obstruction.

[`limits`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialNamesHalting.lean#L23) · [`ThreeBody.SpatialNamesHalting`](../../CHECKING.md#checking-one-main-theorem)

<a name="when-a-program-supplies-the-starting-velocities"></a>

## [Fixed invariants](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/FixedData.md)

With energy and linear and angular momenta fixed, future contact remains undecidable on a family of approximation programs that eventually return exact fractions. Direct fractions admit an integer test on this family.

[`physical`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialShearDecision.lean#L56) · [`ThreeBody.SpatialShearDecision`](../../CHECKING.md#checking-one-main-theorem)

<a name="exactly-two-launches-lead-to-a-collision"></a>

## [A sphere of admissible velocities](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/VelocitySphere.md)

For fixed collinear positions and the prescribed invariants, the velocities in the specified range form a sphere. Just two points give collisions, both recurrent.

[`classify`](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialShearPoles.lean#L85) · [Proof list](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/AuditVelocitySphere.md) · [`ThreeBody.SpatialShearPoles`](../../CHECKING.md#checking-one-main-theorem)
