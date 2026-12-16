# Can two different orbits leave the same collision record?

[Counting the possibilities](#how-many-orbits-fit) · [The two launches](#two-escaping-systems) · [Proof](#why-there-cannot-be-a-third) · [Check in Lean](#review-the-result) · [Audit](AuditTwoOrbits.md)

**Yes. Even if you know the total energy and angular momentum, two different sets of masses can explain the same detailed record of a collision. Lean proves there can be at most two explanations with those inputs.**

The instrument measures one number, the moment of inertia about the center of mass. It tells us how spread out the three bodies are. The observation is the shape of that graph near a single instant when two bodies meet and the third stays separate.

At the collision time $`\tau`$, use the clock $`t=\tau+u^3`$. Order 16 means the [value and first 16 derivatives](SharpOrders.md#what-an-order-means) of $`I(\tau+u^3)`$ at $`u=0`$. This is the [least order guaranteed to identify the motion](AnyContact.md) if we know all three masses, gravity and energy. Here **none of the masses are given**.

## How many orbits fit?

The bounds apply to spatial Newtonian motion, at every collision angle, with no need to identify the colliding pair. Energy and angular momentum are measured about the center of mass. Only the magnitude of the angular momentum is used.

| Extra information beyond the order-16 record | If the slope of $`I(t)`$ is nonzero | If the slope is zero |
| --- | --- | --- |
| Energy and angular momentum | [At most 2](../ThreeBody/SpatialDoubleTwoOrbits.lean#L75) | [At most 2](../ThreeBody/SpatialDoubleTwoOrbits.lean#L75) |
| Energy alone | [At most 2](../ThreeBody/SpatialDoubleTwoOrbits.lean#L88) | [At most 4](../ThreeBody/SpatialDoubleFour.lean#L97) |
| Angular momentum alone | [At most 2](../ThreeBody/SpatialDoubleTwoOrbits.lean#L88) | [At most 4](../ThreeBody/SpatialDoubleFour.lean#L100) |
| Neither | [At most 4](../ThreeBody/SpatialDoubleFour.lean#L94) | [At most 120](FiniteOrbits.md) |

Every bound of two in the table is attained. At zero slope, [three orbits can fit even through order 17](ThreeChoices.md#three-orbits-fit-the-same-collision-record) when either energy or angular momentum is given. We do not know whether the bound of four is sharp in any row. When the slope is nonzero and the observed collision passes an [energy sign test](../ThreeBody/SpatialDoubleFree.lean#L41), [two suffice](../ThreeBody/SpatialDoubleFree.lean#L58) with no extra measurement. That bound is also attained.

When two orbits have the same energy and angular momentum magnitude, [this six-coefficient test](AngleTest.md) tells us whether the next derivative separates them. [A second example](CollisionData.md) has exactly two orbits through 19 and one for each order-20 record. [In a family with zero limiting internal energy](SharpAngles.md#why-order-16-can-miss-a-difference) the size record alone leaves exactly two orbits at 16 and one at 17.

[The tie can last through order 23](LongMatch.md). One mass ratio in the colliding pair exceeds 100,000 and the other is below 2. The same examples give a [sharp limit on the accuracy needed to distinguish the orbits](LongMatch.md#what-if-the-instrument-has-a-small-error).

We count a complete [orbit](../ThreeBody/SpatialSignalStart.lean#L30) from a regular start, including its initial positions, velocities, lifetime and later binary collisions. A change of labels, a rotation or reflection, a translation or a uniform change of velocity gives the same explanation. If gravity is unknown there is [one freedom to change scale](OneGraph.md). Fixing gravity removes it.

[Order 16 is the first order](FiniteOrbits.md#infinitely-many-motions-through-order-15) at which the list is always finite. One more sufficiently accurate reading [determines the entire size graph](FiniteOrbits.md#one-more-size-reading).

With neither conserved quantity supplied, [five orbits can fit through order 17](MoreOrbits.md#five-motions-one-record). If we know all three masses and gravity instead, [two can fit through order 19](MoreOrbits.md#two-motions-with-the-same-three-masses). [Order 20 then settles the motion](Twenty.md).

One order earlier, [a test at order 15](FreeDirection.md) decides which records can hide a continuous range of sixteenth coefficients.

The count concerns exact collision data. We still lack a practical algorithm for finding all the candidates. For a given finite list of predictions, [the sampling theorem](ThreeChoices.md) describes how much information can survive measurement error.

## Two escaping systems

Here is one pair of examples, rounded for comparison. In both systems set gravity to 1. The outside body A moves directly away from the center of mass of B and C at the instant they collide. The pair’s limiting line makes the same angle with that outward direction in each system. The squared cosine is $`1/3`$.

| At the first collision | System 1 | System 2 |
| --- | ---: | ---: |
| Mass of A | 0.341197 | 0.456512 |
| Mass of B | 4.558375 | 2.432239 |
| Mass of C | 0.621798 | 1.017671 |
| Combined mass of B and C divided by A’s mass | 15.182372 | 7.557113 |
| Distance from A to the collision | 1.767457 | 1.574924 |

Both have moment of inertia 1 at the collision. Its slope is about 4.112868. The total energy is about −6.350593 and the angular momentum is zero. No relabeling or common change of mass units can [match the two mass lists](../ThreeBody/SpatialMagicOrder.lean#L110).

[The existence proof](../ThreeBody/SpatialDoubleWitness.lean#L83) starts both systems with three distinct positions. Choose any sufficiently short positive time to their first collision. The launch data can be chosen so that both pairs collide at that time. In each system the third body escapes at least linearly and the pair stays a bounded distance apart. Other candidate motions need no escape assumption. **Exactly two orbits fit the size record through order 16, even without an independent measurement of energy or angular momentum.**

There is more freedom if we drop the requirement of escape. Keep these two exact mass lists. Choose [any real energy and any slope](../ThreeBody/SpatialDoubleWitness.lean#L70), including zero for one or both. There are still two different launches with a common order-16 record. These choices can change the record itself. Giving the common energy and zero angular momentum leaves exactly those two orbits.

### What distinguishes them?

[Lean proves that the escaping pair still agree through order 17](../ThreeBody/SpatialSweepTwins.lean#L65). The [independent calculation](../checks/research/impact_twins.py) finds a strict difference in the coefficient of $`u^{18}`$, about $`-0.000104511`$. The size curves separate very slowly near the collision. The degree-18 difference for this pair is an interval computation.

## Why there cannot be a third

The key step is to bound the number of possible **mass ratios**. Start with a fixed energy and angular momentum magnitude. At just [order 14](../ThreeBody/SpatialDoubleTwoOrbits.lean#L46), the data already leave at most two ratios. At [order 16](../ThreeBody/SpatialDoubleRecover.lean#L62), each ratio gives at most one complete orbit.

Here is the argument for the first step. Write $`a,b,c`$ for the masses with $`a`$ outside the collision. Let $`z`$ be the cosine of the angle used above. Define

```math
\begin{aligned} q&=(b+c)/a,& r&=1/(1+q),\\ s&=\frac{bc}{(b+c)^2},& w&=qs,\\ C&=s^3 q^2(1+q),& T&=r(3z^2-1). \end{aligned}
```

[The comparison at contact](../ThreeBody/SpatialDoubleMeasurement.lean#L38) forces $`C`$ and $`T`$ to be the same for all candidates. We also have $`w^3=C(1-r)`$. The [order-14 term](../ThreeBody/SpatialDoubleProfile.lean#L81) fixes the product of two functions of $`r`$,

```math
\begin{aligned} B(r)&=w^2-3Cr,\\ A(r)&=28r+20T-\frac{35T^2}{r}. \end{aligned}
```

The first factor is positive. If two different ratios are possible, the [fourth angular polynomial](SharpOrders.md#two-ranges-of-angles) is negative for both and the second factor is positive too.

As $`r`$ increases, $`B`$ falls ever faster, while $`A`$ rises at a rate that can only decrease. Suppose three values $`r_1<r_2<r_3`$ gave the same product. From the first to the second, the decrease in $`B`$ times $`A(r_2)`$ must equal the increase in $`A`$ times $`B(r_1)`$. From the second to the third the same balance uses $`A(r_2)`$ and the smaller $`B(r_3)`$. Divide each balance by its interval length. The left side strictly increases and the right side decreases. [Both balances cannot hold](../ThreeBody/SpatialDoubleTwo.lean#L38).

Why does four enter the table? The graph reveals the magnitude of the pair’s internal energy. There are at most two signs. With a nonzero slope or either conserved quantity given, [fixing that sign determines both conserved quantities](../ThreeBody/SpatialDoubleSigns.lean#L38). Each sign then leaves at most two orbits. The [sign test](AxialContact.md#what-the-eight-readings-determine) rules out the extra choice or covers zero internal energy.

## Constructing the example

For a parameter $`D>1`$, set

```math
\begin{aligned} S&=\frac{4}{D^2+D+4},& v^2&=SD+\frac{1-S}{D^2},\\ q_1&=\frac{D-1}{1-v^3},& q_2&=\frac{q_1v^3}{D}. \end{aligned}
```

Take $`v>0`$. Use $`4s_1=S`$ and $`4s_2=SD/v^2`$ to split each pair’s mass. Normalize the outer binding and the moment of inertia at the collision to 1. Point the ray from B to C so that $`z=-1/\sqrt3`$. The terms through 15 agree. [The comparison at 16](../ThreeBody/SpaceFlyoutCoulombImpactDuoSixteen.lean#L70) reduces to the equation

```math
\begin{aligned} &\frac{147}{2}\sqrt{\frac{1-S}{3}} \left(1-v^2+\frac{S(D-1)}2\right)\\ &\qquad=\frac{303}{7}(D+1)(1-v^3). \end{aligned}
```

Lean proves [opposite signs at two rational endpoints](../ThreeBody/SpatialMagicBoundary.lean#L73) and [exactly one root above 1](../ThreeBody/SpatialMagicRoot.lean#L92). Its value is $`D\approx1.8911017643038467`$. This uniqueness concerns the parameter in this family. The global count of two comes from the separate mass-ratio argument.

## Review the result

Follow [the setup instructions](Verification.md) and build `ThreeBody.SpatialDoubleWitness`. Save the following as `Two.lean` and run `lake env lean Two.lean`.

```lean
import ThreeBody.SpatialDoubleWitness
open ThreeBody.Space.Tidal.LongRange
open Impact
#print Double.Trial
#print Double.Trial.matched
#print Double.Trial.same
#print Double.Trial.Two
#print Double.Trial.Four
#print Double.Trial.ExactlyTwoFree
#print Magic.Joined
#print Magic.Strong
#check Double.Trial.two_ratios
#check Double.Trial.two_with_one
#check Magic.sharp_free
#print axioms Double.Trial.two
#print axioms Double.Trial.four_free
#print axioms Double.Trial.four_energy
#print axioms Double.Trial.four_spin
#print axioms Magic.sharp
#print axioms Magic.sharp_free
#print axioms Magic.unique
```

For the independent tests, use Python 3.12 with `python-flint==0.9.0` from the repository root.

```sh
cd checks/research
python3 -B impact_twins.py
python3 -B impact_masses.py
```

* [The tilted escaping pair](../checks/research/impact_twins.py) uses 1,024-bit interval arithmetic to isolate the parameter more closely, check the escape inequalities and independently evaluate all three Newton equations in series form.
* [Further examples with different masses](../checks/research/impact_masses.py) use exact arithmetic. They include coefficient lists that first differ at orders 14, 15, 16, 18, 19 and 20. The script checks its order-20 difference against the [two global motions proved in Lean](CollisionData.md#how-small-is-the-difference).
