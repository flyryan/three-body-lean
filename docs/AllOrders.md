# One finite comparison at any time

[The graph](#comparing-two-motions) · [The data](#could-any-collision-produce-these-numbers) · [Example](#try-three-equal-masses) · [Lean](#check-the-proofs) · [Audit](AuditAllOrders.md)

Suppose two astronomers propose different motions for the same observation. Each predicts a graph of how spread out the three bodies are. Could their graphs match in great detail today and still disagree next year?

**There is a finite level of detail that rules this out.** The same level works for every pair of motions, even if the astronomers disagree on all three masses. It works at any shared instant, including the moment two bodies collide. Lean proves this level exists. Its exact value is open.

There is a second question we can answer. Given a list of numbers someone says they measured at a collision, could any three bodies moving under gravity have produced it? There is [a test for each finite list](#could-any-collision-produce-these-numbers). If every finite beginning of a longer record passes, a single motion can produce the entire record.

## Comparing two motions

Start each system with three separate bodies in space. Use positive masses, Newtonian gravity and the [same rule for continuing through a binary collision](Spatial.md). Measure time and size in common units. Size is the moment of inertia about the center of mass,

```math
I(t)=\sum_{i=1}^3 m_i\|q_i(t)-c(t)\|^2.
```

Choose a time $`\tau`$ in both histories. Ordinary derivatives can fail at a collision, so we use a clock that slows down near the measurement. Put $`t=\tau+u^3`$ and take the Taylor coefficients at $`u=0`$.

```math
J_n=\left.\frac{1}{n!}\frac{d^n}{du^n}I(\tau+u^3)\right|_{u=0}.
```

[One finite order](../ThreeBody/SpatialAllRowsUniform.lean#L72) $`N`$ works for all choices above. The two lists $`J_0,\ldots,J_N`$ agree exactly if and only if the graphs agree on their entire maximal histories. The [formal conclusion](../ThreeBody/SpatialSignalOutcomes.lean#L25) includes

* the same lifetime, past and future, including any finite time of triple collapse,
* the same size at every time and the same dates of binary collisions,
* the same one of [seven kinds of final motion](FinalMotion.md) if the masses and gravity agree and the motions continue forever into the future.

This compares **graphs**. Two different motions can draw the same graph. See [what extra information can identify an orbit](OneGraph.md). The result assumes exact numbers. It gives no tolerance for errors in real observations.

There are [least orders](../ThreeBody/SpatialHiddenEnergyBound.lean#L56) for the comparison at a known binary collision and for the comparison at an arbitrary instant. Both must be at least 26 since [two orbits agree through 25 and then separate](HiddenEnergy.md). The first order could be smaller than the second. The [explicit upper estimate for ordinary time](FiniteRecord.md#an-explicit-upper-bound-outside-lean) uses a different clock and covers ordinary observations only.

There is a shorter route if you can make one more measurement at a nearby time. At a binary collision, [order 16 always leaves a finite list of orbits](FiniteOrbits.md). [One sufficiently accurate reading](FiniteOrbits.md#one-more-size-reading) then identifies the complete graph.

## Could any collision produce these numbers?

Suppose we have proposed values for some of the $`J_n`$ at a binary collision. We can even have gaps in the list.

1. Seek [eleven real numbers satisfying the mass and geometry conditions](CollisionData.md#a-test-for-any-record-through-order-20). Include any required condition on energy and squared angular momentum.
2. Using these **same** eleven numbers, [compute the coefficients](../ThreeBody/SpaceFlyoutCoulombImpactProgBook.lean) as far as needed. Require equality at each supplied order.

[Lean proves the test in both directions](../ThreeBody/SpatialAllRowsFits.lean#L90). A physical collision supplies such numbers. Conversely, for any chosen gravity constant $`G>0`$, a passing list can be realized as a **first collision**. One can start with the three bodies separate at any sufficiently short time before contact. The construction chooses the masses. It makes no promise for an arbitrarily long wait or a prescribed mass triple.

For a finite list, the coefficient equations are polynomial in the eleven unknowns. If the extra conditions are polynomial equations or inequalities too, this is a finite real algebra problem. The [recurrence](../ThreeBody/SpaceFlyoutCoulombImpactProgStep.lean) evaluates a candidate. Finding one, or proving none exists, may take much more work.

### An infinite list

Imagine finding a motion that accounts for the first ten numbers, a different one for the first hundred, and so on. Suppose this works for **every** finite beginning. [One motion then accounts for all the numbers](../ThreeBody/SpatialAllRowsConsistent.lean#L69), even if the candidates had different masses, collision dates or gravity constants. The same condition on energy and squared angular momentum can be required throughout.

Two useful consequences go in different directions.

* [Every impossible list has a finite error we can detect](../ThreeBody/SpatialAllRowsConsistent.lean#L85).
* [No fixed number of entries screens out every impossible list](../ThreeBody/SpatialAllRowsExtension.lean#L50). Take a real collision, copy its coefficients as far as desired and far enough to determine the others, then increase the next coefficient by one. Even with all later entries set to zero, no physical collision fits.

The finite comparison above starts with two actual motions. Here the proposed list may have errors arbitrarily far along.

## Why a finite comparison exists

The key step is that the number of unknowns stays fixed as we ask for more derivatives.

1. [Newton's equations give each collision coefficient](../ThreeBody/SpatialAllRowsEncoding.lean#L77) as the output of the same recurrence. For two candidates each coefficient difference is a [polynomial with rational coefficients in 22 variables](../ThreeBody/SpatialAllRowsFormula.lean#L95).
2. Each new equality adds a polynomial to a growing ideal. In a polynomial ring with finitely many variables that chain must eventually stop growing. Every later difference is then a polynomial combination of earlier ones. The [finite test](../ThreeBody/SpatialAllRowsFinite.lean#L51) also works for any fixed selection of orders. Its bound can depend on that selection and controls agreement on those orders alone.
3. For the infinite list, take a candidate fitting through that bound. Every longer successful candidate agrees with it on all the selected coefficients. This proves [consistency](../ThreeBody/SpatialAllRowsConsistent.lean#L49) without taking limits of the masses.
4. For two actual histories, analyticity in the slowed clock turns agreement at every order into agreement on a short interval. [Continuation gives the full graphs](../ThreeBody/SpatialAllRowsGlobal.lean#L65). At an ordinary time, [the change of clock](../ThreeBody/SpatialAllRowsUniform.lean#L46) lets us recover order $`m`$ in ordinary time from order $`3m`$ in the slowed clock. Combine the two bounds with the [ordinary comparison](FiniteRecord.md).

## Try three equal masses

Take three unit masses and $`G=1/9`$. At collision the third body is one unit from the pair and is moving both outward and sideways. The pair's limiting internal energy is zero. The centered energy and squared angular momentum are each $`4/9`$.

[Lean constructs a motion for all time](../ThreeBody/SpatialAllRowsExample.lean#L90) with exactly this record. In this example the size graph through order 15 already identifies the orbit [up to the stated equivalences](AngleTest.md#what-counts-as-one-orbit), even against alternatives with unknown masses and gravity.

From the repository root after [setup](Verification.md), print the coefficients through order 18.

```sh
lake build \
  ThreeBody.SpatialAllRowsExample
echo '18 2 3 1 2 3 5 1 1 7 5 2 1' \
  '0 1 1 3 1 9 0 1 1 4' |
  lake env lean --run \
    checks/research/ImpactRows.lean
```

The first integer selects the last order. Change 18 to 24 to continue. The remaining numbers are numerator and positive denominator pairs in the order $`I,\Lambda,z,p,y,V,a,g,h,w,r`$. Here are a few entries to check.

| Order | Exact coefficient |
| ---: | ---: |
| 0 | 2/3 |
| 3 | 4/3 |
| 4 | 1/2 |
| 6 | 10/9 |
| 10 | 4/7875 |
| 15 | 1/810 |
| 18 | −29146147/1936406250 |

[Lean proves the rational recurrence correct at every order](../ThreeBody/SpaceFlyoutCoulombImpactProgPhysical.lean#L71). The command runs it in the interpreter. The [independent calculations](../checks/README.md#collision-coefficients-at-any-order) compare 2,604 exact coefficients, including cases in three dimensions.

## Check the proofs

Build as above, save this as `Review.lean` and run `lake env lean Review.lean`. The [audit](AuditAllOrders.md) lists the supporting results.

```lean
import ThreeBody.SpatialAllRowsExample
open ThreeBody.Space
open Tidal.LongRange.Impact
open ContactSeries
open Lift
#print Signal.SameRecord
#print Controls
#print Universal
#check universal
#check least
#print Fits
#print Produces
#check batch_criterion
#check all_orders
#check common_motion
#check false_extension
#check Example.exact_record
#print axioms universal
#print axioms least
#print axioms common_motion
#print axioms Example.exact_record
```
