# Can the sides of a falling triangle trade places?

[Project](../README.md) · [Proof index](ProofIndex.md#16-side-ordering-from-rest) · [Newtonian example](../ThreeBody/BoxCrossing.lean#L44) · [Numerical check](../checks/verify_side_order.py)

Drop three bodies from rest at the corners of a triangle. The three distances start out different. While the bodies are still forming a triangle, can the shortest side become the second shortest? Can the longest side lose its lead?

**With equal masses, neither can happen. With unequal masses, both are possible.** This is a claim about which outcomes are possible as the starting triangle varies. It leaves room for individual unequal-mass triangles to keep their original ordering.

## What the theorem says

Fix three positive masses and a positive gravitational constant. Take ordinary Newtonian gravity in the plane. Stop observing before the first time the three bodies line up or collide.

* [All three comparisons](../ThreeBody/OrderingIff.lean#L79) hold for **every** release from a triangle with three different side lengths if and only if the three masses are equal.
* [One chosen pair of sides](../ThreeBody/OrderingIff.lean#L67) keeps its order for every such release if and only if the masses at their **unshared** endpoints are equal. The mass where the sides meet is unrestricted.
* For two unequal endpoint masses, an order change can occur [arbitrarily soon](../ThreeBody/ShiftApex.lean#L60) and arbitrarily close to any isosceles starting triangle with those two sides equal and a different third length. Both the [shorter pair](../ThreeBody/DropFamilies.lean#L51) and the [longer pair](../ThreeBody/DropFamilies.lean#L60) can exchange order.

These are statements about the **whole interval** before the first lineup. An early swap alone does not settle which body will be in the middle at the first lineup. A later swap could undo it.

## A specific release

Set $`G=1`$. All three velocities are zero.

| Body | Mass | Starting position |
| --- | ---: | --- |
| Apex | 1 | $`(-10^{-9},4)`$ |
| Left | 2 | $`(-3,0)`$ |
| Right | 3 | $`(3,0)`$ |

The apex starts one billionth of a unit to the left of center. The left arm is slightly shorter. Gravity pulls the apex more strongly toward the heavier right body. The motion of the base matters too, so we need to compare both changing lengths.

Let $`D`$ be the squared length of the left arm minus the squared length of the right arm. [Lean proves](../ThreeBody/BoxCrossing.lean#L44) all four statements below.

1. The triangle stays noncollinear and its base stays longest through time $`0.001`$.
2. The left arm starts shorter and finishes longer.
3. The two arms tie exactly once in that interval, at a time strictly between **0.000375 and 0.000548**.
4. The rate of change of $`D`$ is strictly positive at the tie. The order really changes.

The inputs are exact. The [existence proof](../ThreeBody/BoxCrossing.lean#L19) keeps every position and velocity within $`0.001`$ of the centered 5–5–6 triangle at rest. The [acceleration estimates](../ThreeBody/BoxCurvature.lean#L58) give $`0.08\le D''\le 0.17`$. Twice integrating from rest gives [bounds at every time](../ThreeBody/BoxCrossing.lean#L32),

```math
-12\cdot10^{-9}+0.04t^2\le D(t)\le -12\cdot10^{-9}+0.085t^2.
```

For an independent numerical check, run the following from the project root. It needs Python 3.10 or later and uses only the standard library.

```sh
python3 checks/verify_side_order.py
```

The script advances the three positions and velocities with two different step sizes and estimates the tie at about **0.00044474959**. Only the wider interval above is proved here.

## Why unequal masses can reverse the order

Start with an exactly isosceles triangle. Call the equal lengths $`\ell`$, the base length $`d`$ and the masses at the left and right endpoints $`m_2,m_3`$. At the release, $`D=D'=0`$. [Newton’s equations give](../ThreeBody/SideDifference.lean#L59)

```math
D''(0)=G(m_3-m_2)d^2\left(\frac1{\ell^3}-\frac1{d^3}\right).
```

There are two contributions. The unequal pulls on the apex contribute the term involving $`\ell^{-3}`$. The motion of the midpoint of the base contributes the term involving $`d^{-3}`$. The mass at the apex cancels.

If the base masses differ and $`d\ne\ell`$, this acceleration has a strict sign. Now nudge the apex sideways so the initial difference has the opposite sign. A mathematical detail matters here. The time for which we know the acceleration’s sign must be **long enough for the arms to switch**.

[Local existence and continuous dependence](../ThreeBody/LocalFlow.lean#L17) give one time interval that works for every sufficiently small nudge. On it the signed acceleration stays above some positive constant $`c`$. [Twice integrating](../ThreeBody/SideGrowth.lean) yields a gain of at least $`ct^2/2`$ in the signed difference. Choose a nudge small enough that this gain exceeds the initial discrepancy. [The resulting crossing](../ThreeBody/Reversal.lean#L46) occurs before any lineup, with three distinct starting lengths. [Uniqueness](../ThreeBody/DropUnique.lean#L42) identifies the ordinary Newtonian motion.

## Why equal endpoint masses protect the order

Project the apex onto the base. With equal base masses, the point where the two arms would tie is the pair’s center of mass. If the projection starts to the right, the right endpoint initially feels a larger gravitational pull from the apex than the left one does. At zero angular momentum, the [equations for the turning of the base](Turning.md#why-the-direction-is-forced) keep the projection on that side of the midpoint. The same argument with the labels reversed covers the left side.

There is a useful [unequal-mass guarantee](../ThreeBody/DropOrder.lean#L46) too. If the projection starts beyond the pair’s center of mass toward the heavier endpoint, that endpoint stays closer to the apex while the triangle remains noncollinear.

## How this relates to the literature

Link, Osburg, Scholz and Quaschner prove the equal-mass result in [Theorem 1.2 of *Dropping Three Bodies*](https://arxiv.org/pdf/2611.41774#page=3) for a family of force laws. Their statement includes the first regular alignment and proves it is reached without a collision. They mention the unequal-mass question in [Section 5.2](https://arxiv.org/pdf/2611.41774#page=20).

The classification here concerns the Newtonian force and strict ordering **before** alignment. It rules out extending that full ordering guarantee to unequal masses. It is consistent with both the paper’s equal-mass result and its separate theorem on the moment of inertia for arbitrary masses. The calculation at equal arms is short, and an earlier version may exist elsewhere. References and independent mathematical review are welcome.
