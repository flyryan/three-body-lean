# Can a calculation tell triple collapse from a very close pass?

[An example](#four-millionths-apart) · [How far the guarantee extends](#one-date-for-a-whole-neighborhood) · [Why the input matters](#what-if-all-the-velocities-are-rational) · [Lean](#check-the-proofs)

**All three bodies can come within five millionths of each other and still avoid triple collapse forever.** We can say in advance when to look. The proof gives a whole range of starting positions and velocities for which the distances at that time are guaranteed.

A second result concerns the information you give a solver. Even when every velocity is rational, a program that supplies better and better estimates can leave an exact yes-or-no question undecidable. With the exact fractions, a single equality test settles this example.

## Four millionths apart

Use three unit masses. Here are the initial position vectors, in the same order as the bodies.

```math
\begin{aligned} Q_1&=(2,-1,-1),\\ Q_2&=(-1,2,-1),\\ Q_3&=(-1,-1,2). \end{aligned}
```

They form an equilateral triangle. Every side is $`3\sqrt2`$, about 4.24 units. Set the strength of gravity to $`G=9\sqrt2`$. If each velocity is the negative of its position, the triangle shrinks to a point at exactly $`2/3`$.

Now change the velocities very slightly. Write $`Q=(Q_1,Q_2,Q_3)`$ and $`P=(Q_1,Q_3,Q_2)`$. Set

```math
\begin{aligned}
V(x)&=-aQ+bP,\\ a&=\frac{1-(x/16)^2}{1+(x/16)^2},\\ b&=\frac{2(x/16)}{1+(x/16)^2}.
\end{aligned}
```

Take $`x=1/(32\cdot10^{12})`$. The launch still has zero energy, zero angular momentum and a stationary center of mass. All three sides start shrinking.

| Time | What Lean proves |
| --- | --- |
| From zero through 0.666666666 | All three bodies remain distinct. |
| Exactly 0.666666666 | Every pair is at least 0.000004 and at most 0.000005 units apart. |
| All future times | The motion continues. The three bodies never meet at a point. |

[Check the example](../ThreeBody/SpatialTripleLimitExample.lean#L55). The last line allows later two-body collisions with the [specified continuation](Spatial.md). We have not determined the smallest distance reached after the observation.

**Why does the motion continue?** With equilateral starting positions and zero or positive energy, [any triple collapse requires exact contraction](StartingData.md). Turning on the second component in the velocity formula breaks that condition. This works even when an earlier lineup or a two-body collision is allowed. The [physical proof](../ThreeBody/SpatialTripleLimitEscape.lean#L36) uses the entire maximal motion.

## One date for a whole neighborhood

Keep the unit masses and let $`0<G\le9\sqrt2`$. The reference launch has initial data $`(Q,-Q)`$ and collapse time $`2/3\le T<1`$. Choose any scale $`0<p<1`$. There is one time $`0<t<T`$ at which **all** the following launches have all three distances between $`4p`$ and $`5p`$.

| Allowed change for each body | Maximum length of the change |
| --- | --- |
| Initial position | $`p^2/160`$ |
| Initial velocity | $`7p^2/80`$ |

Changes may point in any direction in three dimensions. The triangle may lose its symmetry. No collision occurs through time $`t`$. The moment of inertia about the center of mass is between $`16p^2`$ and $`25p^2`$ at that time. The [neighborhood theorem](../ThreeBody/SpatialTripleLimitClock.lean#L48) makes no prediction about later collapse for an arbitrary change inside this range.

To find the time, follow the unperturbed triangle until its sides are $`p`$ times their initial lengths. [The remaining time](../ThreeBody/SpatialTripleLimitClock.lean#L22) satisfies

```math
\begin{aligned} T-t&\le p,\\ \frac{4p^3}{9}&\le (T-t)^2\le\frac{14p^3}{G}. \end{aligned}
```

At $`G=9\sqrt2`$, take $`p=r^2`$. Then [the exact observation date](../ThreeBody/SpatialTripleLimitExample.lean#L22) is $`t=2(1-r^3)/3`$. Choosing $`r=1/1000`$ gives the example above.

### How the error stays under control as gravity grows

Let $`s`$ be the current time, $`u`$ the current scale of the reference triangle and $`w=-du/ds`$ its inward speed in scale units. Use the largest Euclidean error among the three bodies. Put $`\delta=p^2/10`$.

While the position error is at most $`\delta/u`$ and $`u\ge p`$, every distance is at least $`4u`$. The [force estimate](../ThreeBody/SpatialTripleLimitAccel.lean) bounds the acceleration error by $`G\delta/(8u^4)`$. The reference motion satisfies $`14uw^2\ge G`$ and its inward speed increases. Two [comparison functions](../ThreeBody/SpatialTripleLimitRates.lean) then give

```math
\begin{aligned} \text{velocity error}&\le\frac{7\delta w}{8u^2},\\ \text{position error}&\le\frac{\delta}{16}+\frac{7\delta}{8u}. \end{aligned}
```

The last expression is strictly less than $`\delta/u`$ since $`0<u\le1`$. A [first time of equality](../ThreeBody/SpatialTripleLimitFirst.lean) is therefore impossible. A finite endpoint before the observation would force the three distances to tend to zero. The positive lower bound [rules that out as well](../ThreeBody/SpatialTripleLimitWindow.lean).

## What if all the velocities are rational?

Take **$`G=1`$** so the masses, gravity, positions and velocities can all be supplied as fractions. In this family, checking whether $`b=0`$ decides triple collapse for $`0\le x\le1/2`$.

Now suppose you get a program instead. Ask for any precision $`n`$. The program returns rational velocities within $`2^{-n}`$ of the true velocities. You can inspect its code. The answers eventually become exact and stay exact. You are given no date or flag telling you when this has happened.

**No algorithm can always finish and decide whether all three bodies meet before time one from this form of input.** Even an algorithm that only needs to confirm the collapsing cases, one that may run forever otherwise, cannot always do so correctly. [Lean checks the distinction](../ThreeBody/SpatialTripleLimitHalting.lean#L26). On this family a search can confirm every complete future, though it may run forever when the three bodies actually collide.

### Where the difficulty comes from

Start with any computer program run on input zero. If it never stops, let $`x=0`$. If it first stops at search stage $`k`$, let $`x=2^{-(k+1)}`$. The [rational approximation program](../ThreeBody/SpatialTripleLimitPackets.lean#L34) only runs a bounded search. If it has seen the program stop, it gives the exact perturbed velocities. Until then it gives the velocities of the reference fall.

[Every approximation](../ThreeBody/SpatialTripleLimitRep.lean#L51) has the same energy and momenta as the true launch, and all sides are initially shrinking. A change hidden beyond the requested precision is small enough to meet the error guarantee. In either case [the velocities eventually supplied are exact fractions](../ThreeBody/SpatialTripleLimitRep.lean#L42).

* If the program never stops, the bodies collapse before time one.
* If it stops, their motion continues forever.

The [two implications](../ThreeBody/SpatialTripleLimitDichotomy.lean#L40) would turn a universal decision procedure into a solution of the halting problem. The calculation being encoded happens in the input program. The bodies need only distinguish zero from an arbitrarily small change.

### Can we at least estimate how close they get?

On **each** complete motion the largest pair distance and the moment of inertia have [positive lower bounds](../ThreeBody/SpatialTripleLimitFloors.lean#L36) throughout the first unit of time. These bounds allow one pair to touch.

Suppose a program always returned an integer $`n`$. Ask only that on complete motions it guarantee that at least one of those two quantities stays at or above $`2^{-n}`$ at each instant in the last $`2^{-n}`$ units before the reference collapse. It may return anything on a collapsing case, as long as it finishes.

[Even this weaker guarantee is impossible](../ThreeBody/SpatialTripleLimitReserve.lean#L73). If $`x\le2^{-(2n+11)}`$, choose $`p=2^{-(n+3)}`$. The [near-miss estimate](../ThreeBody/SpatialTripleLimitReserve.lean#L36) puts **both** quantities below $`2^{-n}`$ inside that time window. A successful guarantee would bound how long one must search for a program that stops.

A similar [limit on advance work estimates](../ThreeBody/SpatialTripleLimitHalting.lean#L52) applies to any computable test that never falsely certifies safe arrival at time one. A total budget rule cannot always allow enough work on the complete cases. A search that runs only until a certificate appears can still work on those cases.

## How this fits the general problem

* [Predicting a position at a time inside the motion](Series.md) and deciding whether the requested time belongs to the motion are different questions.
* [The binary collision examples](FixedData.md) have a similar input issue. Here the event would end the maximal motion.
* [Doron-Arad and Mossel, Theorem 1](https://arxiv.org/pdf/2612.22767#page=4), report PSPACE-hardness for approximating a pair distance with **explicit rational data** on collision-free intervals. Their [discussion](https://arxiv.org/pdf/2612.22767#page=7) distinguishes fixed time from a fixed initial system. The obstruction here concerns a yes-or-no question with program-supplied velocities. It leaves the general triple-collapse decision problem for explicit fractions open.

## Check the proofs

[Build the project](Verification.md) or run `lake build ThreeBody.SpatialTripleLimitExample`. Save this as `Review.lean` and run `lake env lean Review.lean`.

```lean
import ThreeBody.SpatialTripleLimitExample
open ThreeBody.Space.TripleLimit
#print here
#print mirror
#print speed
#print shot
#print Fixed
#print Edges
#print When
#check common
#check Nearby.estimates
#check dated
#check family
#check million
#print packet
#print decode
#print input
#check primitive
#check exact_velocity
#check accuracy
#print Launch
#print Collapse
#print Future
#check dichotomy
#check limits
#check no_budget
#print Reserve
#print Floors
#check miss
#check equivalent
#check no_reserve
#check rational_problem
#print axioms common
#print axioms million
#print axioms primitive
#print axioms accuracy
#print axioms exact_velocity
#print axioms dichotomy
#print axioms limits
#print axioms no_budget
#print axioms rational_problem
```

[All checked declarations](AuditNearCollapse.md) · [Tests from starting data](StartingData.md) · [Cost of a forecast](Prediction.md) · [All results](../README.md#all-findings)
