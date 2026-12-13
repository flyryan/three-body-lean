# Which lineups lie just beyond reach?

[Project](../README.md) · [First lineup](BrakeMap.md) · [Proof index](ProofIndex.md#23-the-boundary-of-the-first-lineup-map) · [Calculation](../checks/README.md#starting-almost-on-a-line) · [Research draft](drafts/brake_map.md)

Place three bodies at the corners of a triangle and let go. When they first form a straight line, measure all three distances. Keep the labels and the actual lengths. Repeat the experiment with different triangles, keeping the masses and total energy fixed.

Some records are impossible. Among those, a few have an interesting property. You can get as close to them as you like.

**Lean proves that these limiting records form exactly three separate curves, one for each choice of the middle body.** Every point on a curve tells you which starting positions the triangles approach, up to moving or reflecting the whole arrangement. The limiting start has three distinct bodies already on a line. The same body stays in the middle throughout the limiting motion.

## Why the time matters

Take masses 3, 4 and 5. Put the first two one unit apart. Place the third 40% of the way along the base and lift it slightly. Multiply all the lengths by the same factor to keep the total energy at −80. Use units with $`G=1`$.

As the lift gets smaller, the time to the first lineup settles near **0.11014**. By then, body 3 is only about **3.31%** of the way from body 1 to body 2. Starting exactly on the line would give a lineup immediately. The positive time answers a different question. It tells us when the first lineups of the nearby triangles occur in the limit.

| Initial height as a fraction of the base | Time | Final fraction along the base |
|---:|---:|---:|
| 0.1 | 0.111530569186701 | 0.035168821219740 |
| 0.001 | 0.110135814525286 | 0.033120155378502 |
| 0.000001 | 0.110135669557612 | 0.033119945798176 |
| 0.000000001 | 0.110135669557467 | 0.033119945797967 |
| Flat calculation | 0.110135669557467 | 0.033119945797967 |

The table shows rounded values from the [interval calculation](../checks/research/verify_brake_map.py). The last row uses the transverse linear equation described in [the draft](drafts/brake_map.md#locating-the-boundary-from-collinear-drops). Four separate spatial integrations check the crossing from both sides of the base at heights $`10^{-1}`$ and $`10^{-6}`$. The repeated digits reflect rounding. The program also checks that each positive height in the table gives a strictly later arrival than the flat calculation.

## The exact claim in Lean

Fix three positive masses, $`G>0`$ and energy $`-h<0`$. Work in a finite-dimensional real inner product space with two perpendicular unit vectors. At rest the positive Newtonian potential $`U=G\sum_{i<j}m_i m_j/r_{ij}`$ equals $`h`$. This fixes the size once the shape is chosen. Use the distance triple $`s=(r_{12},r_{23},r_{13})`$.

Let $`D`$ be the set of starting triples from noncollinear releases and let $`P`$ be the set of resulting first lineups. A binary collision counts as a lineup. The equilateral release goes to the triple collision at the origin. Both are included in $`P`$. The surrounding space for $`P`$ is the plane of nonnegative triples in which one distance is the sum of the other two. [Two coordinates](../ThreeBody/LineCoordinates.lean#L66) identify this space with an ordinary plane.

| Statement | Lean proof |
|---|---|
| Adding the limiting starts gives exactly the distinct-body configurations with $`U=h`$. | [All sources](../ThreeBody/FlatSources.lean#L84) |
| The first-lineup map extends to a homeomorphism $`\overline D\to\overline P`$. It is proper, so bounded final records come from bounded starting records. | [Closed map](../ThreeBody/ClosedLineups.lean#L26) and [properness](../ThreeBody/ClosedRelease.lean#L41) |
| At every added record the release and the elapsed time converge in both directions. | [Forward](../ThreeBody/ClosedRelease.lean#L60) and [reverse](../ThreeBody/ClosedLineups.lean#L36) limits |
| The boundary in the lineup plane is exactly $`\overline P\setminus P`$. It comes from ordinary flat releases. | [Frontier](../ThreeBody/ClosedLineups.lean#L53) and [flat starts](../ThreeBody/ClosedLineups.lean#L75) |
| The domain is a closed disk with three points of its rim removed. The open disk maps exactly onto $`P`$. | [Disk theorem](../ThreeBody/DiskBoundary.lean#L62) |
| Each remaining arc maps to a proper curve. These curves are disjoint, cover the boundary, keep their middle label and satisfy $`U>h`$ with all distances positive. | [Embedding](../ThreeBody/BoundaryArcs.lean#L30), [labels and energy](../ThreeBody/BoundaryArcs.lean#L35), [union](../ThreeBody/BoundaryArcs.lean#L56) and [disjointness](../ThreeBody/BoundaryArcs.lean#L72) |

To see the three curves, put bodies 1 and 2 at 0 and 1 before adjusting the size. Say body 3 is at $`1+z`$. Reflection lets us take $`\operatorname{Im}z\ge 0`$. On the real axis the [three intervals](../ThreeBody/ShapeEdges.lean#L24) are $`z<-1`$ for body 1 in the middle, $`-1<z<0`$ for body 3, and $`z>0`$ for body 2. The [coordinate change](../ThreeBody/ShapeDisk.lean#L26) $`w=(z-i)/(z+i)`$ takes this half-plane to a disk. The missing points represent shapes with a coincident pair at release. At fixed finite energy a release cannot have a zero separation. Final collisions are allowed.

## How the proof deals with a flat triangle

The usual comparison of two falls uses the inverse of a matrix built from their two relative position vectors. That inverse fails when the starting vectors lie on a line.

The proof follows a symmetric two-by-two matrix $`R`$ alongside the positions and velocities. Write $`X`$ for the matrix of two relative position columns in mass coordinates and $`L(X)`$ for the symmetric force matrix, so $`\ddot X=-X L(X)`$. The auxiliary equation is

```math
\dot R=-R^2-L(X),\qquad R(0)=0.
```

For a triangle before its first lineup, $`\dot X=XR`$. The [joint differential equation](../ThreeBody/JointField.lean#L34) still makes sense on a line of three distinct bodies. For a flat start the limiting time is [exactly the lifetime](../ThreeBody/ClosedRelease.lean#L73) of the joint system. The gravitational motion itself [continues regularly through that instant](../ThreeBody/FlatFall.lean#L41).

One direction of the proof keeps the comparison matrix bounded on every shorter interval and [passes to the limit](../ThreeBody/EdgeClock.lean#L39). For the other direction, suppose the joint system survived longer. Nearby triangles would still have a finite comparison matrix through their first lineup. That would keep their area positive, a contradiction.

To recover the starting configuration, compare two limiting falls ending at the same labeled distances. Even if the matrix diverges at the last instant, [the endpoint comparison tends to zero](../ThreeBody/SupportGauge.lean). The comparison increases during the common part of the falls. A difference in duration forces a [strict difference in energy](../ThreeBody/SupportClock.lean#L20). At the same energy the [initial distances agree](../ThreeBody/SupportClock.lean#L42). The proof [derives the needed inequalities from Newtonian releases](../ThreeBody/EdgeSupport.lean#L45) and then [proves the inverse is continuous](../ThreeBody/EdgeInverse.lean#L61).

## Can we tell by size alone?

Choose any lineup with three positive distances. Keep their proportions fixed and vary the overall size. [Every such direction reaches its boundary curve](../ThreeBody/LineWindow.lean#L54). Normalize the distances so $`U=h`$ at size 1.

Lean gives [a first and a last boundary size](../ThreeBody/LineWindow.lean#L26), $`0<a\le b<1`$. Every size below $`a`$ has exactly one release. Sizes above $`b`$ cannot even be approximated. Both endpoints are limits. The [single-cutoff statement](../ThreeBody/LineWindow.lean#L69) currently assumes that this direction meets the curve only once. A simple curve can bend back across a ray, so the topological result alone leaves that assumption open.

## Relation to the literature

Moeckel, Montgomery and Venturelli discuss this extension in their [Remark on the Range](https://arxiv.org/pdf/1109.1089#page=2). Their [Theorem 1](https://arxiv.org/pdf/1109.1089#page=1) also addresses the equilateral puncture, a different limit. The proofs here include both limits for all positive masses.

The Lean results above concern continuity, uniqueness and the geometry of the attainable set. The [draft](drafts/brake_map.md) also discusses real analyticity and a first zero of a transverse determinant. Those stronger statements and the interval software require separate checks. A literature comparison and independent review of the mathematical formulation remain important.
