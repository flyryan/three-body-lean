# Counting launches at nonnegative energy

[Subject index](README.md#earlier-lineups-and-exact-decisions) · [Reader’s guide](../ResearchMap.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

<details>
<summary>Definitions and results used below</summary>

* [A · Action, straight paths and the first lineup](collision_minimizers.md)
* [E · Two measurements of a direct launch](direct_pair.md)
* [F · First lineups for unequal masses](shape_rays.md)
* [S1–S4 · Excluding an earlier lineup](shape_barrier.md)

</details>

Fix three positive masses, $`G>0`$, a labelled noncollinear starting placement and the center velocity. We count **velocities**, without prescribing a time. Isolated binary encounters use the usual analytic continuation. There is no cutoff on how many such encounters or ordinary line-ups a candidate may have. This section concerns the first total collision in the future. We give a proof for review.

**Theorem J.** At each fixed energy $`h\ge0`$ the following statements hold.

1. In centered planar coordinates the set of all collapsing states over noncollinear placements is an embedded real analytic four-manifold. Its projection to the four placement coordinates is proper and onto. Each fiber has finitely many connected components.
2. At regular placements the number of collapse velocities is finite, odd and locally constant. These placements form an open dense set of full measure. A regular fiber persists under small simultaneous changes of the masses, gravity, nonnegative energy and placement, with the same count.
3. At **zero energy every noncollinear placement has finitely many collapse velocities**, including critical values of the projection. The theorem asserts no oddness at a critical value. On compact subsets of the noncollinear placements, with masses and gravity in compact positive ranges, the zero-energy counts are uniformly bounded.

The statements about velocity apply in space as well. At a noncollinear placement a collapsing state has zero angular momentum, and its centered velocities necessarily lie in the plane of the triangle. This plane is invariant, including across regularized binary collisions. The assertions use the equilateral limit and direct tail of a noncollinear collapse, the minimizing comparison of Theorem A and the analyticity established in Theorem E. The argument for part 3 needs only the interior ellipse coordinates of Theorem F and existence of a first arrival at each binary point.

## The projection and its degree

Work in a fixed plane with centered mass-orthonormal coordinates $`X`$ of rank two. For each collapsing state, follow the motion to an ordinary point on its final incoming leg with $`d<\kappa+\delta`$ as in (S3). Choose a fixed positive elapsed time to this point. The physical flow to that time is a local analytic diffeomorphism even when there have been isolated binary encounters. Indeed across each such encounter use an analytic regularized flow between ordinary neighborhoods, solving for the outgoing parameter by the implicit function theorem where the clock derivative is positive. Its inverse follows the same equations backward. Equivalently use the all-pairs flow. Local choices of sections are analytic and positive normalizing constants may be fixed or chosen smoothly and analytically on a parameter neighborhood. In that flow $`|h|=h`$ on the parameter half-space, so this choice extends analytically for purposes of the chart across its boundary.

By (S3) a nearby state at the prescribed energy leading to collapse must now be on the direct graph. Conversely every such match collapses. Therefore the inverse image of that graph is a local analytic chart of the entire collapse set. The target graph is analytic in the placement and parameters. For dependence on masses and $`G`$, the hyperbolic splitting in Theorem E is uniform locally and its spectral projections are analytic by a resolvent contour separating the positive and negative spectra. The contraction proof there works with parameters in a small complex neighborhood. At $`h=0`$ the direct energy inverse also extends analytically by the strict derivative sign. These observations justify using one-sided parameter neighborhoods in the assertion of persistence.

The velocities are bounded over compact ordinary placements and compact parameters by $`K=h+U`$. The collapse set is relatively closed. Indeed for a noncollapsing state, strict increase of $`\dot I`$ and completeness in forward physical time give $`\dot I>0`$ at some finite ordinary point. This holds on an open neighborhood and prevents collapse. This proves properness, also when parameters vary. Surjectivity follows from the direct branch alone. The fiber is a compact real analytic set, hence has finitely many connected components by [Bierstone and Milman, Corollary 2.7](https://www.numdam.org/item/PMIHES_1988__67__5_0.pdf#page=10).

The inverse function theorem and compactness give finite fibers with locally constant counts over regular values, including persistence under the stated parameter variations. Sard's theorem gives the full-measure conclusion, and properness makes the regular-value set open. On either orientation component the proper projection has degree one modulo two. At an equilateral placement (S2) forces a direct launch and the local direct graph projects diffeomorphically. Equivalently, connect any regular placement to an equilateral one by a smooth path within that component. A perturbation in the middle makes it transverse to the projection, keeping the ends fixed. This follows by applying Sard to translations of the path times a bump positive outside the regular end neighborhoods. The inverse image is a compact one-manifold, whose boundary has even cardinality. This proves the parity assertion. See also [Milnor on degree modulo two](https://web.math.ucsb.edu/~bigelow/books/MilnorDiff.pdf#page=15).

## A first variation through all encounters

We now take $`h=0`$ and use the ejection direction. Put $`D=\langle X,\dot X\rangle=\dot I/2>0`$ in this direction. Along a differentiable variation of zero-energy ejections the following identity holds at every ordinary point, even with the endpoint time varying,

```math
                       2\,\delta D=\langle\dot X,\delta X\rangle .
 \tag{J1}
```

It holds first on the noncollinear initial portion by the direct endpoint formula. There $`2D`$ is the free-duration minimum and its endpoint derivative is the terminal momentum. One may start on a common early section of a local family pulled back from the direct graph above. At fixed elapsed physical time the derivative of the difference of the two sides of (J1) is

```math
      2\delta K-\langle\ddot X,\delta X\rangle
                       -\langle\dot X,\delta\dot X\rangle=\delta E=0,
```

since $`\dot D=K`$ at zero energy. A parameter-dependent physical time adds zero to the difference because $`2\dot D=\|\dot X\|^2`$. At an intervening binary write (J1) at a fixed regularizing parameter $`s`$ and multiply by $`dt/ds`$. Both sides are analytic in $`s`$, using $`D`$ in lifted variables and $`X_s`$ in place of $`(dt/ds)\dot X`$. The identity thus continues across the isolated zero of the clock derivative. This proof requires no differentiation of a divergent physical velocity at the collision.

Suppose a fiber at a fixed placement $`X`$ were infinite. At an accumulation point, [analytic curve selection](https://www.numdam.org/item/RO_2006__40_3_303_0.pdf#page=3) applied to the punctured fiber produces a nonconstant analytic arc of ejection velocities. By (J1), $`D`$ is constant on it. At $`X`$, zero angular momentum is one linear constraint on the four velocity entries. Prescribing $`D`$ is a second independent one. Intersecting this affine two-plane with the kinetic sphere gives an ordinary circle, since a point would not contain the arc. **All of the circle must belong to the fiber.** Locally the fiber is defined by analytic equations. Their restrictions to this circle vanish identically near any accumulation point of the intersection. The subset where an interval of the circle belongs to the fiber is nonempty and open, and is closed by properness and the same identity argument. The direct launch is isolated by its local graph, so every member of the proposed circle has already passed a line-up in the ejection direction.

## One circle would have to cover another

Take each member back to its initial noncollinear ejection, up to rotation, reflection and Newtonian similarity. The equilateral homothety is excluded. This gives a **continuous injection** of the proposed velocity circle into the circle of initial shape rays. To see continuity, choose a point on the early direct portion by the local charts. Reflect if needed to use the positive hemisphere. Follow its shape in the direct field (F1) to the fixed ellipse $`B(n,p)=2`$ of (F2), in either time direction. The strictly transverse intersection depends continuously on the data. The choice gives the same intersection throughout the initial portion. Only the disk coordinate is used, so reflection does not introduce a second copy.

For injectivity, one ellipse point determines one ejection up to similarity and orthogonal alignment, including its continuation beyond all isolated binaries. Along it $`v=D/\sqrt r`$ increases strictly on every nontrivial time interval. Indeed $`v'=\|w\|^2/2`$ and a constant shape on an open segment would be homothetic for the whole orbit. The similarity-invariant $`v`$ has the same prescribed value at $`X`$ for the entire velocity circle. Thus two members on the same ray have to occur at the same stage. The size is fixed, and any orthogonal map fixing a full-rank placement is the identity on the plane. The velocities coincide. A continuous injection of a circle into a circle is onto, since a proper compact connected subset lies in an open interval and cannot be homeomorphic to a circle.

It remains to exclude surjectivity. The issue is a **return** to a shape after first contact. Uniqueness before first contact on its own does not exclude this.

## Two incompatible binary exits

Let $`p_i=m_jm_k/W`$ be the weight of the edge $`i=jk`$, $`\sum p_i=1`$, and set $`l_i=\sqrt{W/M}\,|q_j-q_k|`$. Then

```math
 r^2=\sum p_i l_i^2,\qquad
 K\ge\tfrac12\sum p_i\dot l_i^2,\qquad
 U=\kappa\sum p_i/l_i .
```

Consider the ray whose first line-up is binary $`i`$. It exists because a minimizing arc to that point cannot have an interior syzygy unless wholly collinear, and a wholly collinear competitor loses by turning the colliding pair, as in Theorem F. Rescale the first hit to $`r=1`$ and denote the time by $`T`$.

For a scalar length from zero back to zero the action with potential $`\kappa/l`$ costs at least $`B T^{1/3}`$, $`B=\tfrac32(2\pi\kappa)^{2/3}`$. Apply the scalar free-endpoint bound of Theorem E on the two halves. For any final length $`l_T`$ a second bound is

```math
 \int_0^T(\dot l^2/2+\kappa/l)\,dt
              \ge l_T^2/(3T)+C T^{1/3},\qquad C=(9\kappa/2)^{2/3}.
```

Indeed put $`x=(9\kappa/2)^{1/3}t^{2/3}`$, use the tangent of $`\kappa/\sqrt{l^2}`$ at $`x^2`$ and complete the square with $`\dot l-2l/(3t)`$. The boundary term $`l^2/(3t)`$ vanishes at zero for finite kinetic action. Combining the binary estimate with the latter bound on the two other edges gives

```math
 2D=\mathcal A\ \ge\ \frac1{3T}+\big(C+(B-C)p_i\big)T^{1/3}.
```

The equality $`2D=\mathcal A`$ extends to the binary by taking the limit. Minimizing the right side over $`T`$, squaring and using $`d=D^2/2`$ at unit size gives

```math
 d_{\rm hit}\ \ge\ \kappa[1+(B/C-1)p_i]^{3/2}>\kappa(1+p_i).
 \tag{J2}
```

Here $`B/C=(2\pi^2/3)^{1/3}>5/3`$. The inequality persists at every later point on the ray by monotonicity. Thus no later ordinary shape can have $`\mathcal U\le\kappa(1+p_i)`$.

Order the weights $`p_1\ge p_2\ge p_3`$, breaking ties arbitrarily. On the trace-one Gram disk draw the chord between the two collinear shapes with adjacent physical gaps equal and with long edge 2 or 3, respectively. On the boundary, the ordering with long edge $`j`$ is the arc between the two binary points **other** than $`j`$. The chosen endpoints therefore separate binary 1 from both other binaries. At either endpoint, with long-edge weight $`s`$,

```math
       \mathcal U/\kappa=\sqrt{1+3s}\,(1-s/2)\le 1+s\le1+p_2
```

by squaring. By convexity in normalized Gram matrices, the entire chord has the same upper bound $`1+p_2`$. After their first hits the projected binary 1 and binary 2 rays cannot touch this chord by (J2). They stay on opposite sides, since the disk coordinate is continuous through every ordinary and binary line-up. These two rays cannot both reach the proposed fixed placement after first contact. This contradicts surjectivity and proves finiteness. $`\square`$

For the compact uniformity assertion one may use the uniform finiteness of fibers of a relatively compact subanalytic family. Cover the compact part of the zero-energy graph in question by finitely many smaller closed coordinate boxes inside the analytic charts, also including the positive parameters. Each restricted incidence set is given by analytic equations and box inequalities on a neighborhood of that box, so it is definable by restricted analytic functions. Its finite fibers have uniformly bounded cardinality by [restricted analytic cell decomposition, Theorem 2.4.8 and Corollary 3.6.19](https://webusers.imj-prg.fr/~antoine.chambert-loir/enseignement/2024-25/omin/omin.pdf#page=48). Bound the desired counts by the sum over the boxes. This is a local boundedness result away from the collinear boundary, with no numerical constant supplied.

At $`h>0`$ the conserved first-variation relation at a fixed endpoint becomes $`\delta(D-hT)=0`$ for variations at fixed $`h`$. It no longer forces $`D`$ to be constant. The circle step cannot be inferred from it. The generic counting result uses none of that step.
