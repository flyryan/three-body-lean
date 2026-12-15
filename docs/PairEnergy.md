# How rapidly do the escape velocity and pair energy settle?

[Theorem in Lean](../ThreeBody/SpatialKeplerResult.lean#L30) · [Which orbits qualify](Detection.md) · [Run the search](Detector.md) · [Axiom audit](AuditDetector.md)

Once A has escaped, it still pulls on B and C. At a great distance A pulls them almost equally. The difference between those two forces is what can change their orbit around each other.

**The pair’s energy approaches a fixed negative value.** At sufficiently late times, doubling the time since launch divides the proved error bound by eight. The escaping body’s relative velocity approaches a fixed nonzero vector, with an error bound that halves when time doubles. These are bounds on the error. The error itself can fluctuate.

This holds for every orbit [recognized by the six comparisons](Detection.md), with any positive masses and gravitational constant in three dimensions. It follows directly from a [successful search on rational starting data](../ThreeBody/SpatialKeplerResult.lean#L38). The constants and the time when the bounds begin may depend on the orbit.

## The statement

Give A, B and C masses $`a,b,c`$. Write $`\kappa=G(b+c)`$. Let $`X=q_C-q_B`$ and let $`Y`$ point from the center of mass of B and C to A. The specific energy of the pair is

```math
e(t)=\frac{\lVert\dot X\rVert^2}{2}-\frac{\kappa}{\lVert X\rVert}.
```

There are a vector $`U\ne0`$, a number $`e_\infty<0`$ and constants $`C_1,C_2\ge0`$ such that for all sufficiently late physical times

```math
\lVert\dot Y(t)-U\rVert\le\frac{C_1}{t},\qquad
|e(t)-e_\infty|\le\frac{C_2}{t^3}.
```

See [`Limits`](../ThreeBody/SpatialKeplerResult.lean#L25) and [the meaning of the bounds](../ThreeBody/SpatialKeplerDecay.lean#L25). The first estimate concerns the motion of A relative to the pair. The second concerns the energy of B and C per unit of their reduced mass. The total energy of the three-body system stays constant throughout ordinary Newtonian motion.

## Where the extra power of time comes from

For the escaping body, acceleration is at most a constant divided by $`t^2`$. [Integrating this bound](../ThreeBody/SpatialKeplerSpeed.lean#L40) gives the first estimate. For the inner pair, the [difference of the external accelerations](../ThreeBody/SpatialKeplerSpeed.lean#L29) is at most a constant divided by $`t^3`$. Bounding the work by its magnitude and integrating would leave an energy error of order $`t^{-2}`$. The proof keeps track of a term that cancels.

Let $`z=-Y`$, $`\alpha=c/(b+c)`$, $`\beta=b/(b+c)`$. The two displacements from A are $`z-\alpha X`$ and $`z+\beta X`$. For a displacement $`v`$ from the center of the pair, remove the constant and linear terms of the potential,

```math
D(z,v)=\frac1{\lVert z+v\rVert}-\frac1{\lVert z\rVert}
       +\frac{z\cdot v}{\lVert z\rVert^3}.
```

The proof [bounds the remainder](../ThreeBody/SpatialKeplerPotential.lean#L38) by $`\lVert v\rVert^2/d^3`$ when both distances are at least $`d>0`$. Now correct the pair energy by the remaining potential,

```math
\widetilde e=e-Ga\left(
\frac{D(z,-\alpha X)}{\alpha}+
\frac{D(z,\beta X)}{\beta}\right).
```

The correction is of order $`t^{-3}`$ because the pair stays bounded and the outer distance grows at least linearly. When we differentiate, the terms involving the velocity inside the pair cancel its change in energy. What remains involves the bounded outer velocity and [the second-order remainder in the force](../ThreeBody/SpaceNewtonTransportRemainder.lean#L53). Its magnitude is of order $`t^{-4}`$.

[Integrate that estimate](../ThreeBody/SpatialKeplerIntegral.lean#L33) and put back the correction. Both contributions are now of order $`t^{-3}`$. The [resulting theorem](../ThreeBody/SpatialKeplerEnergy.lean#L41) also proves that the limiting energy stays strictly negative.

## Relation to earlier work

[Chazy’s 1922 paper, pp. 80–82](https://www.numdam.org/item/ASENS_1922_3_39__29_0.pdf#page=53) uses the corresponding disturbing potential and gives convergence rates for orbital elements. The calculation here uses displacement vectors and a remainder estimate. It does not require choosing the direction of closest approach or excluding a circular limiting orbit. The review question is how the precise physical quantities, rates and hypotheses compare with the classical results.

To locate the pair on its orbit at a given time, [the phase proof](Kepler.md#how-the-proof-keeps-time) uses the extra power of time in the energy estimate.

## Checking the calculation

[Install the dependencies](Verification.md#run-from-source), then run

```sh
lake build ThreeBody.SpatialKeplerResult
lake env leanchecker --fresh ThreeBody.SpatialKeplerResult
```

The [first example](../ThreeBody/SpatialKeplerResult.lean#L43) includes the direct kernel check on the initial state. The [general derivative identity](../ThreeBody/SpatialKeplerCorrection.lean#L56) is where to check the mass factors and the signs.
