# One collision at any angle

[Main theorem](../ThreeBody/SpatialEverySixteen.lean#L43) · [Two difficult angles](#why-the-angle-matters) · [Check in Lean](#check-in-lean) · [Audit](AuditAnyContact.md)

Imagine watching three bodies through an instrument that reports a single number. It rises when the bodies spread apart and falls when they draw together. A heavy body counts more than a light one. You never see where any individual body is.

**If you know the masses, gravity and total energy, a single binary collision leaves enough information in that number to identify the entire motion.** It works even when you have no idea which bodies collided, at what angle they approached, or what happens to them later.

Without a separate energy measurement, [order 20 always works](Twenty.md). The result on this page explains how knowing the energy brings that down to 16. [A test using three coefficients](Reversal.md) brings it down to 19 whenever the motion is asymmetric about the collision. [The exact worst case for a given list of masses](MassTest.md) can be lower still.

The number is the moment of inertia $`I`$ about the center of mass. You need very precise information about its shape near the collision. Just knowing its value and the date would leave many possibilities.

## What to measure

Suppose the collision occurs at time $`\tau`$. Two bodies meet while the third stays separate. The usual time derivatives of $`I`$ can blow up there. Change the spacing of the clock marks by writing

```math
X(u)=I(\tau+u^3).
```

Near zero the new clock examines a tiny piece of physical time in great detail. A step of 0.1 on this clock covers 0.001 time units from the collision. [Lean verifies](../ThreeBody/SpaceFlyoutCoulombImpactPhysicalChart.lean#L65) that $`X`$ has a convergent power series near zero.

Compare the value and the [derivatives through order 16](../ThreeBody/SpaceFlyoutCoulombImpactJetOrder.lean#L34) of $`X`$ at zero. There are 17 entries including the value. Several entries are forced by the equations. These are exact local coefficients. Reading the size at 17 separate times would be a different experiment.

| What you have | What follows |
|---|---|
| Derivatives through order 16 at one collision | [Every direction works](../ThreeBody/SpatialEverySixteen.lean#L43). |
| Derivatives through order 13 | [Enough outside two exceptional directions](../ThreeBody/SpatialEveryTilt.lean#L43). |
| Exact size samples accumulating at another date | [Enough if the first motion has a collision somewhere in its lifetime](../ThreeBody/SpatialEveryRemote.lean#L43). |
| Derivatives at launch or another ordinary date | [Some finite order works](../ThreeBody/SpatialEveryRemote.lean#L53) under the same collision hypothesis. Its value is unspecified. |

All four rows use the same known masses, gravitational constant and total energy. Here energy is measured in the center-of-mass frame. The last two rows allow the observations to lie far from the collision. The limit date of accumulating samples must be inside the lifetimes of both motions.

If the colliding bodies have equal mass, the [size record through 16 suffices by itself at fixed masses and gravity](SharpAngles.md#when-the-colliding-bodies-have-equal-mass). Energy can be recovered by order 14.

## What a match guarantees

Both systems consist of three positive point masses in space. They start at three distinct positions. We use Newtonian gravity and the [regularized continuation](Spatial.md) at isolated two-body collisions. Each motion extends for its maximal lifetime.

Only the first system has to be known to have a collision at the chosen date. A competing system has to exist there. The argument [detects the collision on the other side](../ThreeBody/SpatialEveryThirteen.lean#L28) and accounts for all possible pairs. No escape, later encounter, special symmetry, energy sign or nonzero slope is required.

Equal data imply all of the following.

* **The [initial positions and velocities](../ThreeBody/SpatialEverySixteen.lean#L51) agree** after one common rotation or reflection, a shift of the origin, a common velocity shift and a renaming that preserves the masses.
* **The same choices work [for the entire motion](../ThreeBody/SpatialEveryFrame.lean#L36).** The two lifetimes agree, including all binary collision dates and the positions at those instants.
* **If the three masses are different, [each body is identified by mass](../ThreeBody/SpatialEverySixteen.lean#L56).** With equal masses, swapping their names changes no measurement.

The converse holds too. Applying these transformations preserves the recorded coefficients. Knowing gravity fixes the scale. The clock is shared, with no time shift between the two launches.

## Why the angle matters

Let B and C collide. Draw the vector $`Y`$ from their center of mass to the third body A. Let $`d`$ be the limiting unit direction from B to C. Write $`z`$ for the cosine of the angle between $`Y`$ and $`d`$.

The proof recovers lengths and dot products of three vectors at contact. They are $`Y`$, its velocity, and $`d`$. The dot products fix the geometry up to rotation or reflection. The internal energy of the pair supplies the remaining dynamical information. The [contact comparison](../ThreeBody/SpaceFlyoutCoulombImpactAllAngles.lean#L38) and [uniqueness argument](../ThreeBody/SpaceFlyoutCoulombImpactAllGerm.lean#L47) carry that local information back to launch and through the whole motion.

The [first eight readings](AxialContact.md) include the effect of the third body on the pair. A [ninth reading](../ThreeBody/SpaceFlyoutCoulombImpactSevenLimits.lean#L34) measures how fast that effect changes. When neither exceptional direction occurs, these readings give the required geometry.

* **Perpendicular approach**, $`z=0`$. The ninth measurement loses sensitivity to a velocity component. For unequal partners a later term recovers its sign. For equal partners a squared component suffices because exchanging the partners reverses their direction.
* **Unequal partners with** $`z^2=3/5`$. A term proportional to $`5z^3-3z`$ vanishes. The [fifth angular polynomial](../ThreeBody/SpaceFlyoutCoulombImpactFinalAngle.lean#L65) retains the sign. At this angle it reduces to $`-27z/50`$ on a unit sphere.

The [higher-order comparison](../ThreeBody/SpaceFlyoutCoulombImpactJetTwin.lean#L58) covers both exceptions. [Order 16 is the smallest guarantee at all angles](SharpOrders.md#when-the-masses-are-known). For each choice of masses and energy, two physical launches can agree through 15 and differ at 16.

## If the masses are unknown

If the energy is missing but all the masses and gravity are known, [at most two orbits fit at order 16](MoreOrbits.md#what-we-gain-by-weighing-the-bodies). A tie can persist through 19. [Order 20 resolves every tie](Twenty.md#why-the-last-tie-has-to-break).

If the masses are unknown too, [two tests at order 15](FreeDirection.md) decide whether an interval of sixteenth coefficients is possible.

At order 16, [energy and angular momentum alone leave at most two orbits](TwoOrbits.md#how-many-orbits-fit), regardless of the collision angle. [Two escaping systems](TwoOrbits.md#two-escaping-systems) show why uniqueness fails in general. [The angle test](AngleTest.md) determines when order 17 breaks such a tie. A [pair with different masses](CollisionData.md) first separates at order 20.

The [nine readings and the cubic-clock derivatives through order 13](../ThreeBody/SpatialEveryThirteen.lean#L58) contain equivalent information at a binary contact. This equivalence even allows different masses, energies, gravitational constants and observation dates.

There is an important limitation. When both motions have zero angular momentum and the same energy, [a match on the first eight readings forces the ninth to agree](../ThreeBody/SpatialEveryConservation.lean#L58). At contact the outside velocity is radial. If $`D=I'/2`$ and $`T`$ is the measured tidal term, its rate is already fixed by $`-3DT/I`$.

As a result, the [two escaping systems at a mass ratio of 6.72](AxialThreshold.md#two-numerical-checks) agree **exactly through order 13** while having different starting data. In fact the [sharp cutoff](../ThreeBody/SpatialEveryThreshold.lean#L77) for a guarantee across all mass splits in the axial problem is identical for eight readings and for derivatives through order 13. This statement retains the axial, slope and energy conditions in [the cutoff theorem](AxialThreshold.md#what-the-cutoff-means). [Order 14 removes this ambiguity](SharpOrders.md#when-the-masses-are-unknown) and also works in [two ranges of tilted collisions](SharpOrders.md#two-ranges-of-angles) with the stated conditions.

## Independent series checks

The [first script](../checks/research/impact_jets.py) tests 149 expansions through degree 14 over the rationals. It independently checks the force equation for each body, derives the observed quantities from the inertia series and changes individual high coefficients to make sure the checks catch the change.

The [angle script](../checks/research/impact_angles.py) constructs 36 pairs of expansions through degree 18. It uses rational arithmetic and, for one direction, exact numbers of the form $`a+b\sqrt{15}`$.

| Test family | Pairs | First unequal coefficient |
|---|---:|---:|
| Perpendicular, unequal partners | 12 | 15 |
| Perpendicular, equal partners | 12 | 16 |
| Unequal partners with $`z^2=3/5`$ | 12 | 16 |

For instance, place A along the second coordinate axis and the colliding pair along the first. With equal partners, compare the two outside velocities $`(3,1,4)`$ and $`(4,1,3)`$. They have the same speed and the same outward component. Their projections onto the collision direction have different magnitudes. The script detects that difference at degree 16.

These calculations test the coefficients independently. By themselves, truncated expansions do not prove existence of trajectories or an optimal order.

## Check in Lean

Build `ThreeBody.SpatialEveryThreshold` with Lake. Save this block as `Contact.lean` and run `lake env lean Contact.lean`.

```lean
import ThreeBody.SpatialEveryThreshold
open ThreeBody.Space.Tidal.LongRange
open Impact
#print Jet
#print FixedStart
#print FixedOrbit
#check sixteen_orbit
#check sixteen_named
#check one_samples
#print axioms sixteen_orbit
#print axioms thirteen_orbit
#print axioms any_thirteen
#print axioms one_launch
#print axioms Eight.spin_free
#print axioms Ambiguous.thirteen_iff
```

Run both independent checks from the repository root with Python 3.12. They use the standard library.

```sh
cd checks/research
python3 -B impact_jets.py
python3 -B impact_angles.py
```

This is a uniqueness theorem for exact measurements. A reconstruction algorithm with error bounds for noisy observations remains a separate problem. The theorem also assumes a collision occurs. It cannot tell us in advance whether arbitrary starting data will produce one.
