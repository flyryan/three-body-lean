# Weighing three bodies from one size record

[What Lean proves](../ThreeBody/SpaceFlyoutCoulombOrbitIdentify.lean#L64) · [The finite test](../ThreeBody/SpatialSignalWeigh.lean) · [Examples](../Readings.lean#L41) · [Audit](AuditSlowPair.md)

Suppose an instrument records the moment of inertia $`I(t)`$ about the center of mass. You know the gravitational constant and the total mass. You cannot see which body is which.

**For Burrau’s triangle, a total mass of 12 and this record force the escaping body to have mass 3. The remaining masses must be 4 and 5, in either order.** A competing solution can start anywhere and with any velocities. We supply no energy as an input. Any solution that fits must have the same energy too.

The result also holds throughout two families of spatial launches. Each launch supplies its own record. All bodies are Newtonian point masses and binary collisions use the [specified continuation](Spatial.md). The instrument must measure mass-weighted size in known units. A picture of the triangle alone does not supply that quantity.

If instead each pair’s distance is available separately at release from rest, [six readings suffice](SixReadings.md) in any noncollinear triangle with at least two different lengths. The three masses are then assigned to the individual bodies without a known total.

For a bounded pair that collide arbitrarily late while one body escapes at least linearly, [a separate theorem](LateWeights.md) recovers the masses from a size graph with no known total. That hypothesis excludes Burrau’s collision-free orbit. Under these escape and collision hypotheses the size graph even [identifies the whole motion](OneGraph.md).

The same moment of inertia can sometimes identify the masses without a prescribed total. [Two binary contacts](ImpactRecord.md#two-different-pairs) give an example of that kind.

## Two ways to provide the measurements

| Data about $`I`$ | What the comparison requires |
|---|---|
| [Exact derivatives at one instant](../ThreeBody/SpatialSignalWeigh.lean#L36) | A finite list beginning with the value of $`I`$. The instant can be launch. Both motions must be ordinary then and start with three distinct positions. |
| [A record at arbitrarily late times](../ThreeBody/SpaceFlyoutCoulombOrbitRecord.lean#L44) | A continuous-time tail, with a known time origin. An offset, a linear drift and an error tending to zero are [allowed](../ThreeBody/SpaceFlyoutCoulombOrbitMarks.lean#L50). |

Both comparisons recover **the energy, the three masses, the speed at which the escaper recedes from the pair’s center of mass and the pair’s limiting separation as a function of time**. The two members of the pair can be interchanged. The record does not give a direction in space.

The [finite-order theorem](FiniteRecord.md) gives one order for all the examples. It proves uniqueness given exact data. Finding a short enough list for a practical measurement remains open. In this version the competing solution need not be assumed to last forever. The matching derivatives force the entire size history and lifetime to agree.

## Three tests

| Total mass | Escaper | Pair | Lean proof |
|---:|---:|---:|---|
| 12 | 3 | 4, 5 | [At rest](../Readings.lean#L48) · [Nearby](../Readings.lean#L41) |
| 198 | 36 | 77, 85 | [At rest](../Readings.lean#L61) · [Nearby](../Readings.lean#L54) |
| 3 | 1 | 1, 1 | [Late record](../ThreeBody/SpaceFlyoutCoulombOrbitCases.lean#L75) |

The first two rows are [Burrau’s triangle](Burrau.md) and [the second right triangle](RightTriangle.md), both with $`G=1`$. The third is the [example with repeated collisions](EnergyRecord.md#three-checked-examples) and $`G=245/968`$.

In the first two rows, each of the nine position coordinates and nine velocity coordinates can vary independently within $`2^{-1200}`$ or $`2^{-152}`$ respectively. Those bounds describe uncertainty in the **launch**. The finite comparison still uses exact derivatives.

## What makes the late record informative?

Start with a solution that lasts forever into the future and has $`I(t)\to\infty`$. Choose any $`h>0`$ and write

```math
D_h p(t)=p(t+2h)-2p(t+h)+p(t).
```

Watch $`D_h p`$ and $`D_{\sqrt 2h}p`$ for the measured record $`p`$. At least one must fail to approach a finite limit. This excludes the constant-distance limit of a circular pair. Each difference compares three readings, but the test uses the functions at arbitrarily late times.

The [error condition](../ThreeBody/SpaceFlyoutCoulombOrbitMarks.lean#L46) is precise. For the difference $`z=p-I`$ we require both time differences of $`z`$ to tend to zero and $`z(t)/(t\log t)\to0`$. The second condition protects the long-term growth coefficient. Matching only two differences without that condition is a weaker observation.

The [classification and fit](../ThreeBody/SpaceFlyoutCoulombOrbitDecode.lean#L67) select a bounded pair with a departing third body. This includes [departure with zero limiting speed](SlowPair.md). The measured function and the two time intervals determine an [energy and separation pattern](EnergyRecord.md). The [fit is unique](../ThreeBody/SpaceFlyoutCoulombOrbitDecode.lean#L49) down to eccentricity and the timing of the orbit modulo one period. The same statement permits a straight-line limit with eccentricity one.

## How the masses enter

Call the escaping mass $`a`$ and the other two $`b,c`$. Put $`S=b+c`$, $`T=a+S`$. Two numbers can be read from the graph.

* The [large-scale growth](../ThreeBody/SpaceFlyoutCoulombOrbitMarks.lean#L69) gives $`K=(GT)^2(aS/T)^3`$. With positive limiting escape speed, the leading terms are $`A t^2+2B t\log t`$ and $`K=AB^2`$. With zero limiting speed, $`p(t)^3/t^4\to(9/2)^2 K`$.
* The [varying part of the record](../ThreeBody/SpaceFlyoutCoulombOrbitRead.lean#L59) gives $`L=2Gbc\sqrt{bc/S}`$. The limiting distance is initially known only after multiplication by $`\sqrt{bc/S}`$.

Knowing $`G,T,K`$ fixes the product $`aS`$. We already know the sum $`a+S`$. There are at most two assignments for the escaping mass, since interchanging $`a`$ and $`S`$ leaves this information unchanged.

The key [sufficient condition](../ThreeBody/SpaceFlyoutCoulombOrbitMass.lean#L62) for uniqueness is

```math
G^2 a^5 < 16 L^2.
```

Indeed, $`4bc\le S^2`$ gives $`16L^2\le G^2 S^5`$ for **any** candidate pair. So the smaller root cannot be the pair mass. Only the actual system needs to satisfy the strict inequality. The competing solution has no such restriction.

The surviving value of $`S`$ fixes $`bc`$ through $`L^2=4G^2(bc)^3/S`$. Sum and product give $`b,c`$ up to order. We can now remove the mass factor from the distance pattern. [The comparison proof](../ThreeBody/SpaceFlyoutCoulombOrbitCompete.lean#L82) also recovers the limiting speed.

For Burrau’s triangle, $`aS=27`$ and $`a+S=12`$ leave 3 and 9. The inequality rules out a pair totaling 3. The other two masses sum to 9 and multiply to 20, giving 4 and 5.

## Check in Lean

Run `lake build ThreeBody.SpatialSignalWeigh`. Save this as `Inspect.lean` and run `lake env lean Inspect.lean`.

```lean
import ThreeBody.SpatialSignalWeigh
open ThreeBody.Space.Tidal.LongRange.Echo
#print Sample
#print Determines
#print Weighs
#check Fit.unique
#check infer
#check Result.fixes
#check Reveals.same_record
#check recurrent_masses
#check finite_masses
#print axioms recurrent_masses
#print axioms finite_masses
```

The [combined build](EnergyRecord.md#check-in-lean) verifies [all eight statements for the two right triangles](../Readings.lean). The last four connect the completed orbit calculations to both mass tests. The [audit](AuditSlowPair.md) covers the general results used by that build.
