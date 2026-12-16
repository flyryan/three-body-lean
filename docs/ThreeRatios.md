# Only three choices of the heaviest mass can require the longest records

[The result](#which-masses) · [A complete example](#the-split-41-to-59) · [The proof](#why-at-most-three) · [Lean](#check-the-proofs)

Fix two masses. Give the third body any mass at least as large as either of them. You want to reconstruct the full motion from one graph of the system’s size near a collision of two bodies.

**At most three choices of the heaviest mass require going past order 18.** At most one requires order 19. At most two require order 20. If the two lighter masses are 41 and 59, all three exceptions occur. Every one of those three masses is irrational.

[The full rule](Thresholds.md) separates 16 from 18 and shows how these exceptions fit into the classification for every mass triple.

## Which masses?

Suppose we know the three masses and the strength of gravity. At a binary collision, we measure the moment of inertia about the center of mass. The collision happens at time $`\tau`$. We record the graph in a time coordinate that makes it analytic at the collision.

```math
I(\tau+u^3)=\sum_{j\ge0}J_j u^j.
```

By “order 18” we mean that the exact coefficients $`J_0`$ through $`J_{18}`$ identify one motion for every such record with those masses, and that some record would still be ambiguous through order 17. We identify motions related by a fixed change of frame or an exchange of equal masses. We are given neither the energy nor the identity of the colliding pair.

[The known-mass theorem](Twenty.md) leaves four possible answers. For any two fixed positive masses $`B,C`$, [Lean counts the exceptions](../ThreeBody/SpaceRarityThree.lean#L62) as the heaviest mass $`A`$ varies over $`A\ge\max(B,C)`$.

| Least sufficient order | Number of possible values of $`A`$ |
| --- | --- |
| 19 | At most one |
| 20 | At most two |
| 16 or 18 | Every other value |

The [same exceptional ratios](../ThreeBody/SpaceRarityThree.lean#L49) work at every positive strength of gravity. They depend only on the split of the two lighter masses. This counts the cases requiring the most coefficients. The [number of separate measurements](SixNumbers.md) is a different question.

[Two cutoffs give the exact count for every split](LightSplit.md). The smaller body’s share of the two lighter masses determines whether all three, just two, only one or no exceptional choices occur.

## The split 41 to 59

Take masses $`100q,41,59`$ with $`q\ge0.59`$. Equivalently, $`q`$ is the heaviest mass divided by the sum of the other two. There are [four distinguished values](../ThreeBody/SpaceRarityTransition.lean#L37) in increasing order $`d<a<b<c`$. These are strict bounds on their locations.

| $`q`$ | Above | Below | Order |
| --- | ---: | ---: | ---: |
| $`d`$ | 56.3682527 | 56.3682528 | 18 |
| $`a`$ | 59.2694056 | 59.2694058 | 20 |
| $`b`$ | 81.0407318 | 81.0407319 | 19 |
| $`c`$ | 95.4551842 | 95.4551844 | 20 |

[This interval for the transition](../ThreeBody/SpaceRarityTransition.lean#L31) has width $`10^{-24}`$. [Lean also proves a bound to 40 decimal places](TwoSigns.md#the-test).

```math
\begin{aligned} d&>56.368252798478494186805563,\\ d&<56.368252798478494186805564. \end{aligned}
```

[Read the full rule in Lean](../ThreeBody/SpaceRarityPhase.lean#L15). Below $`d`$ the answer is **16**. From $`d`$ onward the answer is **18** except at the three individual points $`a,b,c`$. The [boundary itself](../ThreeBody/SpaceRarityPhase.lean#L34) needs 18. The rule is unchanged by rescaling all three masses or relabeling them.

For example, with 41 and 59 fixed, a third mass of 5,600 needs order 16 and a third mass of 5,700 needs order 18. A third mass of exactly $`100a`$ needs order 20. If you replace $`a`$ by the nearby decimal 59.2694057 the answer drops to 18. Every terminating decimal there misses the exceptional point, however many digits you keep.

[Lean proves that all three exceptions are irrational](../ThreeBody/SpaceRaritySharp.lean#L56). Any **rational** $`q`$ for this split therefore needs only 16 or 18. These conclusions concern exact coefficients and exact masses. They give no bound on the precision needed to tell nearly identical records apart.

The boundary $`d`$ is [algebraic of degree 29](TwoSigns.md#why-degree-29). It too is irrational. For rational $`q`$, [two polynomial signs distinguish 16 from 18](TwoSigns.md). [Two neighboring fractions](MassPrecision.md) determine the exact accuracy needed to distinguish them under a denominator bound.

### Try four rational inputs

From a built checkout, run

```sh
lake env lean --run MassOrder.lean \
  5600 41 59 5700 41 59 \
  59.2694057 0.41 0.59 \
  81.04073185 0.41 0.59
```

The last two rows use the same split in smaller units so the first number in each triple is $`q`$ itself. The four answers are 16, 18, 18 and 18. The calculator accepts [exact fractions](MassTest.md#try-the-calculator).

## Why at most three?

1. **Find the ties.** [At most two motions can remain at order 16](MoreOrbits.md). To require order 19 or 20, those two must still agree through order 18. The [collision equations](../ThreeBody/SpaceRarityCosts.lean) reduce the two possibilities to zeros of two functions along a curve. Each point of the curve gives at most one value of the mass ratio.
2. **Count the crossings.** For the order-19 equation the derivative at every relevant zero is strictly negative. [Two downward crossings would be impossible](../ThreeBody/SpaceRarityTurns.lean#L23). For order 20, a related sign test [allows the derivative to vanish at most once](../ThreeBody/SpaceRarityTurns.lean#L33). Three zeros of the function would give two different zeros of its derivative by [Rolle’s theorem](../ThreeBody/SpaceRarityTurns.lean#L56).
3. **Check the derivative signs everywhere they matter.** The proof uses [interval arithmetic](../ThreeBody/SpaceRarityCheck.lean) with outward rounding. A box either excludes a zero or gives the required derivative sign. [Lean checks the implications](../ThreeBody/SpaceRaritySigns.lean#L36), the coverage and the [resulting counts for the masses](../ThreeBody/SpaceRarityLocation.lean#L38).
4. **Show that three can happen.** For the split 41 to 59, [three separate sign changes](../ThreeBody/SpaceRarityPatches.lean#L37) establish existence. [The physical mass lists](../ThreeBody/SpaceRarityActual.lean#L34) realize the orders shown at $`a,b,c`$. The count rules out any others. The separate change from 16 to 18 follows from [an attained maximum](../ThreeBody/SpaceRarityCut.lean#L47) and [a test that includes the endpoint](../ThreeBody/SpaceRarityCut.lean#L70).

### Why a rational input misses the three points

The proof works even if the other quantities describing a collision are irrational. It uses [a valuation ring of the real field](../ThreeBody/SpaceRarityPlace.lean#L21) to reduce the equations to a field of prime characteristic. A rational mass ratio leaves only finitely many possibilities for its reduced value, including the case of a denominator divisible by the prime. The proof checks the boundary cases as well.

The [order-19 obstruction](../ThreeBody/SpaceRarityIrrational.lean#L26) uses 19 as the prime and the [order-20 obstruction](../ThreeBody/SpaceRarityIrrational.lean#L35) uses 107. Each exclusion works for other splits satisfying the corresponding congruence. This argument does not settle whether every rational triple avoids both exceptional orders.

## Check the proofs

Save this as `Review.lean` in the repository root.

```lean
import ThreeBody.SpaceRarityPhase
open ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
open Rarity
#print price
#print ratio
#print curvature
#print heaviest
#print Rarity.costs
#print Rarity.ListAt
#check Rarity.catalogue
#check ListAt.three
#check ListAt.prices
#check Rarity.at_most_three
#print Rarity.Example
#check Rarity.sharp
#check Example.exact_masses
#check Rarity.no_rational_nineteen
#check Rarity.no_rational_twenty
#check Rarity.rational_split
#print Rarity.Diagram
#check Rarity.diagram
#check Diagram.order
#check Diagram.prices
#check Diagram.read
#check Diagram.affordable
#check Diagram.transition_is_eighteen
#check Diagram.rounding
#print axioms Rarity.catalogue
#print axioms Rarity.at_most_three
#print axioms Rarity.sharp
#print axioms Example.exact_masses
#print axioms Rarity.rational_split
#print axioms Rarity.diagram
#print axioms Diagram.read
#print axioms Diagram.rounding
```

```sh
lake build ThreeBody.SpaceRarityPhase
lake env lean Review.lean
lake env leanchecker --fresh \
  ThreeBody.SpaceRarityPhase
```

In the code `price M n` says that a record through order $`m`$ always suffices exactly when $`n\le m`$. The [definition](../ThreeBody/SpaceRarityCosts.lean#L38) quantifies over every $`m`$. [All declarations and axiom sets](AuditThreeRatios.md) are listed separately.

### Independent arithmetic checks

```sh
python3 -B checks/research/impact_places.py
python3 -B checks/research/impact_exceptions.py --run
```

[The first script](../checks/research/impact_places.py) reconstructs all 126 modular witnesses and checks that altering each one breaks the corresponding test. [The second](../checks/research/impact_exceptions.py) uses the same reduced equations, with a separate contraction calculation and rational Bernstein subdivision. It encloses the four ratios to 40 decimal places. It rejects 16 shifted boxes and compares all eight rational endpoint answers with the Lean executable.

The endpoints around $`d`$ give orders 16 and 18. Both endpoints around each of $`a,b,c`$ give 18. This explains why a search using decimals can miss all three exceptions. [Lean confirms the 40-place bounds for the transition](../ThreeBody/SpaceRarityDigits.lean#L20). For the [three isolated exceptions](../ThreeBody/SpaceRaritySharp.lean#L56), the extra decimal places come from the separate calculation.

[The calculator](MassTest.md) · [The two motions at order 19](MoreOrbits.md#two-motions-with-the-same-three-masses) · [Full proof index](ProofIndex.md)
