# What the distances tell us about a Newtonian triple

> **Experimental.** This comparison has its own replay. Ten of the selected endpoints still assume a classification or existence theorem. See [scope](../README.md#triples).

A triangle released from rest changes shape before its first alignment. A moving triangle can turn in space without changing shape. At a binary collision one of its side lengths even loses differentiability. These are three reasons to distinguish **order of lengths**, **lengths as functions of time**, and the single scalar **moment of inertia**.

[Triples.lean](Triples.lean) gives the arguments with one set of Newtonian definitions. All masses and $`G`$ are positive. The first question concerns the plane. For the remaining questions the bodies move in three dimensions. At an ordinary instant the positions are distinct, possibly collinear.

## Which body lies in the middle?

At the first alignment of three distinct bodies, the longest side joins the outer two. For a scalene triangle dropped from rest, the initially longest side always predicts the outer pair **if and only if the masses are equal**. The [prediction](Triples.lean#L2147) is quantified over drops that reach a first alignment without a collision. The [stronger conclusion](Triples.lean#L2158) for equal masses includes existence and strict ordering up to and including alignment.

In fact, [it suffices](Triples.lean#L1853) that a largest mass lie opposite the intermediate side. While the triangle has positive oriented area, four combinations of the side angular momenta increase from zero. Their signs exclude a first tie of lengths. A quotient of two determinants then satisfies $`w'>w^2`$ with $`w(0)=0`$, so the triangle cannot persist indefinitely. The angular momentum of the shortest edge and the energy bound exclude its collapse before alignment. See the [determinant argument](../Alignment/SideOrder.md).

For masses $`1,2,3`$ at $`(\epsilon,2),(-1,0),(1,0)`$ with $`\epsilon>0`$ sufficiently small, side 12 is longest initially. **Body 2 is in the middle** at alignment. At $`\epsilon=0`$ the two longer sides tie initially, and the mass imbalance determines which one moves ahead. Continuous dependence keeps the final order after perturbing the initial tie in the opposite direction. [The same construction](Triples.lean#L1997) gives an open set of failures for every unequal mass triple after relabelling.

## How many derivatives of the three lengths suffice?

Fix the labelled masses and $`G`$. At an ordinary launch, compare each length and its derivatives through order $`n`$. The [least sufficient order](Triples.lean#L4900) for **every** choice of velocities giving the prescribed positions and admissible first rates is

| Configuration at launch | $`n`$ |
| --- | ---: |
| Collinear | 2 |
| A nonequilateral triangle | 3 |
| Equilateral, with unequal rates | 4 |
| Equilateral, with equal rates | 5 |

[Agreement through this order](Triples.lean#L4815) fixes all three labelled lengths throughout the maximal interval, including binary encounters, and fixes the interval itself. [Sharpness](Triples.lean#L4872) means that at one lower order some two launches at those same positions and rates disagree later.

For cyclic edges $`X,Y,Z`$ with sum zero, the first two derivatives give the three numbers $`|X|^2,X\cdot\dot X,|\dot X|^2`$ and their cyclic counterparts. Newton's law determines the acceleration terms. The resulting Gram matrix has only one missing scalar,

```math
d=X\cdot\dot Y-\dot X\cdot Y.
```

Collinearity already determines it. Otherwise $`d`$ enters the third derivative of a squared length multiplied by a constant times $`|Y|^{-3}-|Z|^{-3}`$. If these factors vanish cyclically, differentiate again. When all the first rates agree too, the next test is at order five. If the three rows agree through second order, the motion stays equilateral. In this last case one can [reverse the circulation](Triples.lean#L4362) directly on the given solution. This constructs the second motion without a general existence proof. The [algebra](../SideLaw/Argument.md), [velocity construction](../Orders/README.md) and [reflection](../Companion/Reflection.md) give the details.

## What remains if we observe only inertia?

Let $`I`$ be the moment of inertia about the center of mass. For two maximal motions with a common interior time $`a`$, even with **different** masses and gravity, [one uniform finite order](Triples.lean#L7433) of the functions

```math
u\longmapsto I(a+u^3)
```

determines whether the lifetimes, inertia graphs and binary collision dates coincide. The order is existential. [Equality on any set accumulating at the shared time](Triples.lean#L7404) also suffices. Neither conclusion identifies the colliding labels.

For the two motions choose the same $`C`$ with $`C+2E>0`$ for both internal energies. Use $`s=\dot I/2+Ct`$ as the independent variable. In these coordinates physical time is a smooth function whose derivative vanishes at a binary. The leading term there is cubic. The derivatives of the inverse clock lie in an algebra with finitely many generators. The ideals generated by successive differences of two inverse clocks therefore stabilize. The differences up to that order satisfy a linear homogeneous system. Zero initial values give equality on a neighborhood. [The clock argument](Dates.md) explains how to pass from the observed derivatives to these initial values and continue equality throughout the lifetime.

## Hypotheses and proof record

The [maximal motion hypothesis](Triples.lean#L292) includes the [local equations and the rule at a binary](Triples.lean#L249), local finiteness of collisions, coalescence at finite endpoints and maximal continuation. It does not prescribe a finite relative speed at a collision.

Two results from the full project enter as explicit hypotheses in this separate file.

* [Existence of maximal motions](https://github.com/flyryan/three-body-lean/blob/33fb2df79e2735b10bd5cc2e5a9127f01dfde441/ThreeBody/Spatial.lean#L33) is used in [three statements](Triples.lean#L4861) about realizing prescribed rates and proving minimality. The upper bounds hold for given motions.
* [Classification by inertia](https://github.com/flyryan/three-body-lean/blob/33fb2df79e2735b10bd5cc2e5a9127f01dfde441/ThreeBody/SpaceFlyoutCoulombReadout.lean#L75) is used in [seven statements](Triples.lean#L7637) adding equality of final motion when the parameters agree and both futures are complete. The lifetime, graph and collision-date comparison is independent of it. See the [final-motion argument](../README.md#final-motion).

The [statement list](Triples-frozen.json) identifies the assumptions for each of the 59 results. The [comparison](Triples-costs.json) counts the supporting proofs of 34 published statements. See the [scope of the checks](../README.md#triples).
