# Which body ends up in the middle?

[Project](../README.md) · [Proof index](ProofIndex.md#16-side-ordering-from-rest) · [Theorem in Lean](../ThreeBody/LongestSide.lean#L61) · [Early changes in side order](SideOrdering.md) · [Recovering the fall](BrakeMap.md) · [Time to lineup](LineupTime.md)

Place three bodies at the corners of a triangle and let go. Suppose all three distances are different. Circle the body opposite the longest side. When the three bodies first line up, will the circled body be in the middle?

**Always for equal masses. For any unequal choice of masses, the prediction can fail.** The three bodies in the counterexamples reach a first lineup in finite time. All three stay separate, even at that instant. The prediction still fails after small changes to the starting positions.

## Exactly what Lean checks

Use Newtonian gravity, positive masses, a positive gravitational constant and zero initial velocities. Keep the labels fixed. A [regular first lineup](../ThreeBody/FirstLine.lean#L19) means the triangle has positive area until time $`T>0`$, zero area at $`T`$, and no collisions on the closed interval. Newton’s equations hold throughout. The [motion and arrival time are unique](../ThreeBody/FirstLine.lean#L36).

| Starting masses | Result for triangles with three different side lengths |
| --- | --- |
| All equal | Every release [reaches a regular first lineup](../ThreeBody/EqualFirst.lean#L76). Every strict comparison of distances survives through that instant. |
| At least two different | After [choosing the labels](../ThreeBody/LongestSide.lean#L56), an [open set of releases](../ThreeBody/Nudge.lean#L62) has side 1–2 longest initially and side 1–3 longest at the first regular lineup. Body 2 ends up between the others, although the initial rule picked body 3. |

[The first classification](../ThreeBody/LongestSide.lean#L61) asks only whether the longest side predicts the middle body whenever a regular first lineup occurs. [The second](../ThreeBody/LongestSide.lean#L83) also requires every scalene release to reach such a lineup and keep all three comparisons throughout. Each universal property holds exactly for equal masses. The classifications quantify over planar starting triangles. The argument applies in the plane of the three initial positions.

### A family to picture

Choose a heaviest body as 3. Choose a lighter one as 2. This works even if two masses tie for heaviest. Put bodies 2 and 3 at $`(-1,0)`$ and $`(1,0)`$. Put body 1 high above their midpoint at $`(0,h)`$, where

```math
h>0,\qquad h^2>1+2m_3/m_1.
```

Move body 1 a little to the right. It is now farther from 2 than from 3. The starting distances, in increasing order, are 2–3, 1–3 and 1–2. At the first lineup **1–3 is the longest**. The proof establishes the result for [every sufficiently small positive move](../ThreeBody/Nudge.lean#L51) and for nearby triangles as well. The statement gives no numerical cutoff on the move.

For example, masses 1, 2 and 3 allow height 4. This tall triangle serves a different purpose from the [5–5–6 example](SideOrdering.md#a-specific-release), where the proof brackets the time of an early exchange of the two shorter sides.

## Why the change lasts

Write $`a=r_{12}^2`$, $`b=r_{23}^2`$, $`c=r_{13}^2`$ and $`D=a-c`$. The base is 2–3. The height condition makes the following [strict inequality](../ThreeBody/NoReturn.lean#L43) hold at the centered start and for nearby starts.

```math
(m_3-m_1)c < (m_1+m_3)(a-b).
```

It [keeps the base shorter than side 1–2](../ThreeBody/NoReturn.lean#L47) while the bodies form a triangle. At the centered start the arms have equal length $`\ell`$ and the base has length $`d<\ell`$. Newton’s equations [give](../ThreeBody/SideDifference.lean#L59)

```math
\begin{gathered}
D(0)=D'(0)=0,\\[5pt]
D''(0)=G(m_3-m_2)d^2(\ell^{-3}-d^{-3})<0.
\end{gathered}
```

So at a small positive time $`r`$ the centered triangle has $`b<a<c`$. Continuity gives the same order then for a small shift to the right, which started with $`D>0`$. A later exchange could still undo that change. This is where the velocities matter.

### Two signs from the velocities

Set $`p=m_2+m_3`$, $`M=m_1+p`$, $`k=m_2m_3M/m_1`$. Use the base vector $`x=q_3-q_2`$ and a scaled vector $`y=p(q_1-q_2)-m_3 x`$ from the base’s center of mass to the apex. The bodies start with zero angular momentum. This lets us [resolve the relative velocities](../ThreeBody/JacobiRates.lean#L49) while the triangle has positive area.

```math
\begin{gathered}
x'=Ax+By,\qquad y'=kBx+Cy,\\[5pt]
L=\sqrt{\|x\|^2\|y\|^2-\langle x,y\rangle^2}.
\end{gathered}
```

Track $`J=BL`$ and $`Z=(C-A)L`$. The first measures turning of the base. The second compares the two diagonal rates in the moving basis. While $`b<a<c`$, [the first decreases and the second increases](../ThreeBody/DropStrain.lean#L61). Both started at zero for the centered release. At time $`r`$, therefore, $`J<0`$ and $`Z>0`$. [Continuous dependence](../ThreeBody/ContinuousRelease.lean#L16) and [strict inequalities](../ThreeBody/TallRelease.lean#L56) carry all three signs at $`r`$ to nearby releases.

Suppose the arms tied again. At the first return to $`D=0`$ from below we would have $`D'\ge 0`$. The [formula at a tie](../ThreeBody/TieRate.lean#L49), with $`b<a`$ and these signs, gives [a strictly negative derivative](../ThreeBody/TieRate.lean#L62). This [excludes the return](../ThreeBody/NoReturn.lean#L57).

### Why there is a lineup to observe

Two hazards remain. A collision might happen first, or the three bodies might keep forming a triangle forever.

* **Distance.** The base is now the shortest pair. The magnitude of its turning momentum cannot decrease. Conservation of energy and [a squared angular momentum identity](../ThreeBody/SpinClearance.lean#L32) give a [positive lower bound](../ThreeBody/SpinClearance.lean#L55) on every distance after $`r`$.

```math
r_{ij}(t)\ge \frac{m_2m_3\,J(r)^2}{2MG(m_1m_2+m_2m_3+m_1m_3)}.
```

* **Time.** The diagonal rate $`A`$ starts at zero, and [its equation](../ThreeBody/JacobiRiccati.lean#L38) gives $`A'<-A^2`$. Consequently $`A(r)<0`$. A noncollinear segment cannot persist [as far as](../ThreeBody/TriangleDeadline.lean#L75) $`r-1/A(r)`$.

The distance bound also bounds speeds, and the time bound then bounds positions. The motion stays in [a compact set of ordinary states](../ThreeBody/ReleaseWindow.lean#L73). The [continuation argument](../ThreeBody/RegularExit.lean#L76) forces [a first zero of area](../ThreeBody/Arrival.lean#L17). Taking limits gives $`b\le a\le c`$. At a regular lineup there is a unique longest side. [Geometry](../ThreeBody/LineGeometry.lean#L38) puts body 2 strictly between bodies 1 and 3.

### The equal-mass endpoint

For equal masses one can label the initial lengths so that $`b<a<c`$. The same distance and time arguments apply. The two shorter sides might still approach a tie at the endpoint. For each comparison, [the pair continues turning](../ThreeBody/LineSpin.lean#L48). At a tie on the line, the third body would be the pair’s midpoint. With zero total angular momentum this would force that pair’s turning to vanish. Lean [rules this out](../ThreeBody/LastComparison.lean#L15) and proves [strict order at the endpoint](../ThreeBody/LastComparison.lean#L65).

## Context and limits

Richard Montgomery’s [2010 questions](https://mathoverflow.net/questions/13933/dropping-three-bodies) distinguish the size of the system from the ordering of its sides. Link, Osburg, Scholz and Quaschner prove the equal-mass side-order theorem for a wider range of force laws in [Theorem 1.2](https://arxiv.org/pdf/2611.41774#page=3). They discuss unequal masses in [Section 5.2](https://arxiv.org/pdf/2611.41774#page=20). Their [matrix equation](https://arxiv.org/pdf/2611.41774#page=9) and [relative-coordinate argument](https://arxiv.org/pdf/2611.41774#page=15) are useful points of comparison.

The unequal-mass result here rules out the universal prediction in Newtonian gravity. It leaves open how to predict the middle body from arbitrary unequal masses and starting triangles. It also leaves the paper’s separate result on the moment of inertia intact. Independent checks of the mathematical interpretation and references to earlier work are welcome.
