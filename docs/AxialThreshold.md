# How much can one collision tell us?

[Sharp cutoff](../ThreeBody/SpatialAliasThreshold.lean#L55) · [Counterexamples](../ThreeBody/SpatialAliasLaunch.lean#L37) · [Check the result](#check-the-result) · [Proof index](AuditAxialThreshold.md)

Two bodies meet while a third is some distance away. We can measure how the **size of the whole system** changes around that instant. Could a different set of masses produce the same measurements?

The answer can change between **6.719 and 6.72**. Those numbers compare the combined mass of the colliding pair with the mass of the third body. We can now say exactly when that ratio alone guarantees a unique answer under the [geometric and energy assumptions](#what-the-cutoff-means).

| Pair mass divided by outside mass | What Lean proves |
|---|---|
| 6.719 | Every split of that mass between the two partners works. |
| At the critical ratio | The guarantee still holds, including equality. |
| 6.72 | There are two different systems whose first collisions give exactly the same eight readings. |
| Any ratio above the cutoff | At least one split fails. Other splits can still work. |

In the ambiguous examples **both systems escape**. They share the same gravitational constant, energy, zero angular momentum and first collision time. They give different size curves if you keep observing.

## What the cutoff means

Let A be the body outside the collision and let B and C meet at time $`\tau`$. Write $`a,b,c`$ for their masses, $`q=(b+c)/a`$ and $`I`$ for the moment of inertia about the center of mass.

The [observation conditions](../ThreeBody/SpatialAliasAdmissible.lean#L38) concern the system being identified.

* The limiting line through B and C passes through A at contact. The relative velocity of A can point in any direction.
* The slope of $`I`$ at contact is nonzero.
* The pair's internal energy is zero or satisfies [one of the two sign conditions](AxialContact.md#the-sign-test).

The observations are $`I(\tau)`$, $`I'(\tau)/2`$ and six successive limits formed from $`I''/2`$ near the collision. See the [first seven quantities](LateWeights.md#the-seven-quantities) and the [signed eighth quantity](ImpactRecord.md). Computing these limits requires exact data arbitrarily close to the event.

Both systems start with the bodies separated. We use the same physical clock and the same regularized continuation at binary collisions. The competing motion can have arbitrary positive masses and gravity, and need only exist at the observation date. No alignment, slope, energy test or escape assumption is imposed on it.

The [uniform guarantee](../ThreeBody/SpatialAliasExact.lean#L36) means that for **every** mass triple at this ratio and every eligible contact, any competitor with the same readings has the same masses and entire motion. The usual freedoms are renaming the bodies, shifting the origin, adding a common velocity and applying a rotation or reflection. If gravity is unknown, the [additional scale freedom](AxialContact.md#what-the-eight-readings-determine) remains.

## The exact boundary

For $`0\le v\le1`$ define

```math
\begin{aligned}l&=q(1-v^3),\\K(l)&=(3+l)(3-2l)^2,\\F(q,v)&=27(1+l)-v^2K(l).\end{aligned}
```

The [exact test](../ThreeBody/SpatialAliasExact.lean#L70) says the guarantee holds if and only if $`F(q,v)\ge0`$ throughout this interval. This is one polynomial inequality in one variable once the ratio is given. It makes no reference to a computed trajectory.

The passing positive ratios form an interval with a [largest element](../ThreeBody/SpatialAliasThreshold.lean#L49) $`q_*`$. In particular, the endpoint belongs to the passing side. Lean checks the following [rational bounds](../ThreeBody/SpatialAliasEnclosure.lean#L106).

```math
\begin{aligned}q_*&\ge 6.719348060616223,\\q_*&< 6.719348060616224.\end{aligned}
```

At the lower bound, divide $`F`$ by $`1-v`$ and expand the resulting degree-ten polynomial in nonnegative terms on two adjacent intervals. At the upper bound a single rational value of $`v`$ gives a negative result. The definitions of the cutoff and the theorem use no decimal approximations.

A separate [split-dependent test](AxialContact.md#what-the-eight-readings-determine) can succeed at any ratio. For instance, it suffices that the heavier partner has at most 33 times the mass of the lighter one.

## Building two actual motions

When the polynomial passes, [the comparison argument](AxialContact.md#how-the-proof-rules-out-a-tilted-alternative) rules out all competing mass ratios. When it fails, a negative value supplies a recipe for two different systems.

Choose a witness $`v`$. Write $`s=4bc/(b+c)^2`$, which equals one for equal partners and tends to zero as one partner becomes very light. Primes denote the competitor. Set

```math
\begin{aligned}s&=\frac{-F(q,v)}{(1+l)(K(l)-27)},\\q'&=\frac{qv^3}{1+l},&s'&=\frac{s(1+l)}{v^2}.\end{aligned}
```

1. The [split calculation](../ThreeBody/SpatialAliasFailure.lean#L75) gives $`0<s<s'<1`$. Both sets of masses are positive. Their outside masses are chosen to give the same leading data at gravity one.
2. The second pair approaches along a [tilted line](../ThreeBody/SpatialAliasAngle.lean#L73). Its squared direction cosine relative to A is $`(3+l)/(3(1+l))`$. Choosing the correct sense along this line makes the signed eighth quantity agree. This step checks the sign lost on squaring the equation.
3. Give both systems unit inertia and unit exterior potential at contact. Choose the same outward expansion rate and energy. The [eight quantities agree](../ThreeBody/SpatialAliasCoincide.lean#L73). One can choose these parameters to [guarantee escape in both systems](../ThreeBody/SpatialAliasEscape.lean#L60).
4. The [launch construction](../ThreeBody/SpatialAliasLaunch.lean#L71) gives regular starting positions and velocities for **any sufficiently small positive first collision time**. In the first system the pair collides arbitrarily late. The proof makes no recurrence claim for the tilted system.

A shared binary contact would force any matching of the two motions to [preserve the outside body and therefore the mass ratio](../ThreeBody/SpatialAliasDifferent.lean#L53). But $`q'<q`$. The [longer-record theorem](OneGraph.md) then rules out identical size graphs.

## Two numerical checks

For $`q=6.72`$ choose $`v=0.59`$. Here are rounded masses and the cosine of the angle between the two directed vectors at contact. B and C are listed heavier first.

| Quantity | Axial | Tilted |
|---|---:|---:|
| A | 0.479846 | 2.596570 |
| B | 3.224554 | 0.565220 |
| C | 0.00001172 | 0.00003742 |
| Cosine | 1 | −0.662184 |

B weighs over 275,000 times as much as C in the first system. The script also tests $`q=8`$ with $`v=0.6`$. In each case it uses the exact construction above, never the rounded table.

The [independent script](../checks/research/axial_threshold.py) checks the lower bound by rational interpolation and the upper bound with a rational witness. It then builds a power series for each body directly from Newton's equations using $`t=\tau+z^3`$. It checks the three individual force equations coefficient by coefficient and computes $`I`$ from the positions.

| Input ratio | Through degree 13 | Degree 14, axial minus tilted |
|---|---|---:|
| 6.72 | All intervals overlap | 0.00000470816482 |
| 8 | All intervals overlap | 0.00558566158 |

These calculations test truncated series and the separation at degree 14. Interval overlap cannot establish equality. [Lean proves exact agreement through degree 13](AnyContact.md#if-the-masses-are-unknown) and the existence of the two motions. [Lean also proves separation at degree 14](../ThreeBody/SpatialFourthOptimal.lean#L50).

## Check the result

From the repository root, run `lake build ThreeBody.SpatialAliasEnclosure`. Save the following in `Threshold.lean` and run `lake env lean Threshold.lean`.

```lean
import ThreeBody.SpatialAliasEnclosure
open ThreeBody.Space.Tidal.LongRange
open Impact.Ambiguous
#print Eligible
#print Universal
#print Example
#print axioms universal_iff
#print axioms restricted_iff
#print axioms beyond
#print axioms enclosure
```

After [installing the numerical dependencies](../checks/README.md), run `python3 -B checks/research/axial_threshold.py`. The script prints the bracket, both mass lists for each example and the first degree at which the series separate.

The [same cutoff](../ThreeBody/SpatialEveryThreshold.lean#L77) applies if the observer uses all derivatives through order 13 of $`I(\tau+u^3)`$. No uncertainty bound for noisy readings or general collision prediction from arbitrary starting data follows.

Using one more order settles the question at every mass ratio. The [exact least order](SharpOrders.md#when-the-masses-are-unknown) for a guarantee at all splits is 12 up to and including the threshold and 14 above it. Outside the axial class, [two systems can still agree at order 16](TwoOrbits.md#two-escaping-systems).
