# How much of one collision is enough?

[Known masses](#when-the-masses-are-known) · [Unknown masses](#when-the-masses-are-unknown) · [Tilted collisions](#two-ranges-of-angles) · [Check the proofs](#check-the-proofs) · [Audit](AuditSharpOrders.md)

Two different launches can have the same masses, the same energy and the same time of first collision. Watch just one number, the [moment of inertia](AnyContact.md), which measures how far the three bodies spread out. Even with perfect precision, you can miss the difference between the launches until you reach **order 16**.

Lean proves that this can happen **for every choice of positive masses and every real value of the total energy**. It also proves that order 16 always settles the question when those quantities and the gravitational constant are given.

## What an order means

Let $`\tau`$ be the time at which two bodies meet while the third stays separate. Change the clock near the collision. Plot the moment of inertia $`I`$ at times $`\tau+u^3`$. This makes the graph smooth at $`u=0`$.

```math
I(\tau+u^3)=c_0+c_1u+c_2u^2+\cdots
```

Knowing the graph through order 12 means knowing $`c_0`$ through $`c_{12}`$ exactly. Some terms always vanish. Others follow from earlier ones. The [translation between coefficients and physical measurements](../ThreeBody/SpatialReadingEquivalence.lean#L31) holds even when the two mass lists differ.

| Orders included | Equivalent information at a binary collision |
| --- | --- |
| Through 10 or 11 | The first seven [readings](AxialContact.md#what-the-eight-readings-determine) |
| Through 12 | Eight readings, including a signed measurement that can distinguish which partner approaches from which side |
| Through 13 | Nine readings, including how the pull of the third body on the pair is changing |

Each result concerns a single collision and an exact local record. In practice a high-order term can be exceedingly hard to measure.

## When the masses are known

For any fixed masses, gravity and centered total energy, [16 is the least order that works at every angle](../ThreeBody/SpatialFourthUniversal.lean#L51). A match through that order fixes the complete [motion and starting data](AnyContact.md#what-to-measure) up to a change of frame and exchanges of equal masses. The colliding pair can be unknown.

If the two colliding masses are equal, [the same order is sharp without supplying the energy](SharpAngles.md#when-the-colliding-bodies-have-equal-mass). In that case we can already recover energy at 12 or 14.

Across all choices of the known masses and gravity, with energy left open, [the least uniform order is 20](Twenty.md). A [test on the three masses](Twenty.md#a-test-using-just-the-masses) guarantees 16 for a wide range of unequal triples.

The proof that 15 can fail starts with [two actual launches](../ThreeBody/SpaceFlyoutCoulombImpactSharpOrders.lean#L103) from distinct positions. For every sufficiently small positive time chosen for their first collision, the two systems agree through order 15. At order 16 the coefficients differ. Their size graphs differ at every sufficiently close time on either side of the collision.

Which collisions can hide the difference that long? At contact let $`Y`$ point from the pair’s center of mass to the third body, let $`V`$ be the velocity of that vector, and let $`d`$ be the limiting unit vector from one partner to the other. Write $`z=(Y\cdot d)/\lVert Y\rVert`$. The [classification](../ThreeBody/SpaceFlyoutCoulombImpactSharpCriterion.lean#L56) leaves two possibilities.

* **Equal partners.** The pair approaches perpendicular to $`Y`$, and $`V`$ has a component perpendicular to $`Y`$. There is room in space to vary the approach direction while keeping the earlier readings.
* **Unequal partners.** The angle satisfies $`z^2=3/5`$ and $`\lVert Y\rVert^2(V\cdot d)=(Y\cdot d)(Y\cdot V)`$. The reading that usually distinguishes the two directions along the pair’s line vanishes, as does its first change.

The classification says exactly which contact data allow examples of this kind with a prescribed short time to first collision. Outside those two cases, [15 suffices](../ThreeBody/SpatialFourthUniversal.lean#L35). Most angles [require at most 13](AnyContact.md#why-the-angle-matters), and even then [12 can fail](../ThreeBody/SpaceFlyoutCoulombImpactSharpTilt.lean#L61).

## When the masses are unknown

First suppose the pair approaches along the line to the third body. The third body can move in any direction relative to the pair. The graph must have nonzero slope, and the collision must pass the [energy sign test](AxialContact.md#what-the-eight-readings-determine). These restrictions apply only to the observed system. Any competing launch is allowed, including a tilted collision with different masses and energy.

Let $`q`$ be the combined mass of the colliding partners divided by the mass of the third body. The [exact cutoff](AxialThreshold.md#the-exact-boundary) $`q_*`$ lies between 6.719348060616223 and 6.719348060616224.

| Actual mass ratio | Least order guaranteed to work for every split of the pair’s mass |
| --- | ---: |
| $`0<q\le q_*`$ | **12** |
| $`q>q_*`$ | **14** |

[Lean proves both rows](../ThreeBody/SpatialFourthOptimal.lean#L56). You need no advance knowledge of the ratio. The guarantee recovers the masses as well as the orbit, with [one scale freedom](OneGraph.md) if gravity is unknown.

Here is how the lower bounds work. For any ratio we can choose unequal partners and [reverse their approach](../ThreeBody/SpatialReadingLower.lean#L57). Two launches agree through 11 and differ at 12. Above the cutoff, [a different pair of launches](AxialThreshold.md#building-two-actual-motions) agree through 13. One collision is on the axis and the other is tilted. Both motions escape with a bounded pair. [Order 14 always distinguishes them](../ThreeBody/SpatialFourthOptimal.lean#L50).

## Two ranges of angles

Order 14 carries a term involving the fourth Legendre polynomial

```math
P_4(z)=\frac{35z^4-30z^2+3}{8}.
```

For the examples above, that term is positive on the axis and negative for the tilted alternative. The **whole** coefficient $`c_{14}`$ can have the same sign in the two systems. Once the earlier terms agree, the [difference of the coefficients](../ThreeBody/SpaceFlyoutCoulombImpactDuoFourteen.lean#L49) isolates the effect.

A [mass comparison](../ThreeBody/SpatialFourthCone.lean#L87) gives a stronger result. It covers **every** positive mass ratio when $`P_4(z)\ge0`$. This means $`|z|`$ is at most about 0.340 or at least about 0.861. Use the exact polynomial at the boundaries.

The [theorem](../ThreeBody/SpatialFourthOrbit.lean#L54) applies under any one of the following [conditions](../ThreeBody/SpatialFourthConstants.lean#L37).

* The slope of $`I`$ is nonzero and the energy sign test passes. This case needs [no independent measurement](../ThreeBody/SpatialFourthOrbit.lean#L64) of the conserved quantities.
* The slope is nonzero and you know either the energy or the magnitude of the angular momentum.
* You know both quantities. The slope can then be zero.

Within those ranges, [14 suffices](../ThreeBody/SpatialFourthResolution.lean#L38) unless the approach is exactly perpendicular to $`Y`$. In that case 14 still suffices when $`V`$ is parallel to $`Y`$ or zero. Otherwise 15 works for unequal partners and 16 for equal partners.

When the angle lies between the two ranges, [different masses can agree through 19](CollisionData.md). With energy and angular momentum magnitude known, [at most two orbits fit](TwoOrbits.md#how-many-orbits-fit) at order 16 at any angle. When the squared cosine is changing, [order 17 identifies the whole orbit](AngleTest.md) and in part of that range order 15 suffices. [These last two bounds are sharp](SharpAngles.md) for the corresponding ranges of squared cosine.

[Two orbits with matching energy and angular momentum](LongMatch.md) can still fit through 23 when the squared cosine is stationary.

## Check the proofs

Build `ThreeBody.SpatialFourthUniversal` using the [pinned Lean toolchain](Verification.md). Save this block as `Orders.lean` and run `lake env lean Orders.lean`.

```lean
import ThreeBody.SpatialFourthUniversal
open ThreeBody.Space.Tidal.LongRange
open Impact
#print FixedOrder
#print Fork.Split
#print Guard
#print Enough
#check fixed_iff
#check Fork.final_tie
#check Ambiguous.uniform_iff
#check FourthBand.alone
#print axioms fixed_minimum
#print axioms Fork.sixteen_sharp
#print axioms Ambiguous.minimum
#print axioms FourthBand.orbit
#print axioms observation_orders
```

From the repository root with Python 3.12 and `python-flint==0.9.0`, run

```sh
cd checks/research
python3 -B impact_orders.py
python3 -B impact_angles.py
```

[The first check](../checks/research/impact_orders.py) compares 54 rational series and 21 pairs of systems with different masses. It reconstructs the coefficients from Newton’s equations and checks the fourth angular polynomial against the difference at degree 14. At $`q=6.719348060616224`$, just above the cutoff, the difference in the normalized example is about $`3.23\times10^{-18}`$. This illustrates why exact uniqueness can coexist with serious measurement difficulty.

[The second](../checks/research/impact_angles.py) checks the exceptional angles with exact arithmetic. The first check also uses interval arithmetic for the examples with different masses. Overlapping intervals test consistency. The proofs of exact equality and physical existence are in Lean.
