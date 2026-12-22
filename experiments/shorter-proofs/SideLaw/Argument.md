# Five derivatives of the three distances

> **Experimental.** This argument depends on spatial library imports. It has no separate fresh replay. See the [comparison table](../README.md#other-comparisons).

Consider three labelled masses moving in $`\mathbb R^3`$ under Newtonian attraction. Fix all three positive masses and $`G>0`$. Observe the three distances at an ordinary instant, taken as $`t=0`$.

**Theorem.** Two maximal motions have the same labelled distances and their derivatives of orders one through five at zero if and only if their time intervals and all three distance functions agree. At a nonequilateral configuration, order three suffices. At an equilateral configuration with at least two distinct distance rates, order four suffices.

The statement uses physical time. A collinear configuration with three distinct bodies is ordinary. At later binary encounters the motions use the [same crossing law](https://github.com/flyryan/three-body-lean/blob/33fb2df79e2735b10bd5cc2e5a9127f01dfde441/ThreeBody/SpatialFlight.lean#L26), with no impulse on the spectator and a common limiting direction of separation. At a finite end of a maximal interval the three bodies meet.

The key distinction is between two motions that differ by a single change of frame and two motions that both stay equilateral. Only the latter case requires a separate dynamical argument.

## One unmeasured scalar

Use the cyclic edges $`X=q_2-q_1`$, $`Y=q_3-q_2`$, $`Z=q_1-q_3`$. Write

```math
S_X=X\cdot X,\qquad H_X=X\cdot\dot X,\qquad K_X=\dot X\cdot\dot X .
```

The equations of motion give $`\ddot X=a_X X+b_X Y`$. With $`M=m_1+m_2+m_3`$ and $`p_X=S_X^{-3/2}`$ the coefficients are

```math
a_X=-GMp_X+Gm_3(p_X-p_Z),\qquad b_X=Gm_3(p_Y-p_Z).
```

Set $`C=X\cdot Y=(S_Z-S_X-S_Y)/2`$ and $`d=X\cdot\dot Y-\dot X\cdot Y`$. This last scalar is unchanged by cyclic permutation because $`X+Y+Z=0`$. Direct differentiation gives

```math
\begin{aligned}
S_X'&=2H_X,\\
H_X'&=K_X+a_X S_X+b_X C,\\
K_X'&=2a_X H_X+b_X(C'-d).
\end{aligned}
```

All three distances are positive near zero. Squaring or taking the positive square root preserves agreement of their derivatives to any given finite order.

Thus two derivatives determine the three rows $`(S_X,H_X,K_X)`$ and their cyclic counterparts. These nine numbers specify the Gram matrix of $`X,Y,\dot X,\dot Y`$ except for $`d`$. For example, $`\dot X\cdot\dot Y=(K_Z-K_X-K_Y)/2`$, and the two remaining mixed products have sum $`C'`$ and difference $`d`$.

**Why five?** Given distance derivatives through order $`n+3`$, the first two equations determine $`K_X`$ through order $`n+1`$. The last then determines $`b_X d`$ through order $`n`$. Suppose the two launches have different values of $`d`$. Since $`b_X`$ itself is measured through order $`n`$, their difference satisfies

```math
b_X(d-\widetilde d)=0\pmod{t^{n+1}}
```

in the ring of truncated Taylor polynomials. The second factor is a unit. Hence $`b_X`$ vanishes to the stated order, and $`S_Y`$ and $`S_Z`$ agree to that order because the derivative of $`s^{-3/2}`$ is nonzero for $`s>0`$. Cycling the labels gives equality of all three sides to order $`n`$.

For $`n=0`$ this requires an equilateral start. For $`n=1`$ it also requires equal rates. For $`n=2`$ the second equation gives equal $`K`$ entries as well. We have now exhausted the alternatives.

## When the angular datum agrees

Equality of the Gram matrices gives a single orthogonal map carrying all four vectors to their counterparts. This holds even if the vectors are linearly dependent. Restoring the origin and its velocity gives a transformation

```math
q_i(t)\longmapsto Rq_i(t)+x+t y.
```

It preserves the Newton equations and the binary crossing law. By maximality the transformed motion agrees with the other one everywhere on its own interval. Applying the inverse transformation gives the reverse inclusion of intervals. This settles the case even if a binary contact intervenes.

## When the three rows coincide

Let $`P,V`$ and $`Q,W`$ be the two sets of initial positions and velocities. For a triple of vectors $`A`$, write $`e(A)`$ for its three cyclic differences. In the product of the two configuration spaces take the linear subspace $`L`$ defined by

```math
(e(A),e(B))=u(e(P),e(Q))+v(e(V),e(W)),\qquad u,v\in\mathbb R.
```

The same two coefficients apply to all six edges. Independent translations of the triangles are allowed. At a point of $`L`$ every edge has squared length

```math
u^2 S+2uvH+v^2K,
```

where $`(S,H,K)`$ is the common initial row. Write $`r`$ for the common length. If $`r>0`$ then every relative acceleration is its edge multiplied by $`-GM/r^3`$. Consequently the paired Newton field maps the ordinary part of $`L\times L`$ into this subspace. For the linear invariance lemma one may assign zero acceleration at a coincident triple. Only smoothness near an ordinary state enters the proof.

The paired initial state belongs to $`L\times L`$. Near each ordinary state of this subspace, solve the restricted differential equation in the subspace. Local uniqueness in the ambient space gives invariance. This is the only local existence argument needed here.

For the global step consider a limit of such times inside the common interval. Continuity of positions puts the limiting position in $`L`$. A binary contact there would make all six lengths zero, a total collision in the interior. Thus both states are ordinary. Their velocities are continuous there, and the phase point belongs to $`L\times L`$ as well. The set of such times is relatively open and closed, hence fills the interval.

Finally, if one interval ended strictly earlier, all its distances would tend to zero there. Continuity would put a triple collision in the interior of the other interval. The same reasoning applies in reverse time. This proves the asserted equality of histories. Its converse follows from agreement on a neighborhood of the observation.

## Sharpness for every mass triple

Place the bodies at the three coordinate unit vectors. The two velocity triples are

```math
\begin{aligned}
V_+&=((1,2,0),(-1,0,1),(1,-1,0)),\\
V_-&=((1,0,2),(1,0,-1),(-1,1,0)).
\end{aligned}
```

For both launches the $`S`$ entries are $`2,2,2`$, the $`H`$ entries vanish and the $`K`$ entries are $`9,6,9`$. The two angular data are $`-6`$ and $`6`$. Every $`b`$ and its first derivative vanish at zero. The displayed differential equations therefore give agreement through order four.

Here is the first discrepancy explicitly. Define $`\Delta F=F_+-F_-`$. Differentiating once more gives

```math
\Delta S_X^{(5)}(0)=-2 b_X''(0)\,\Delta d(0).
```

Indeed the force term in $`H_X'`$ uses only the squared distances, and every other term in $`K_X'''`$ either agrees or contains $`b_X(0)`$ or $`b_X'(0)`$. Since $`S_Y''(0)-S_Z''(0)=-6`$, we have $`b_X''(0)=9Gm_3/2^{5/2}`$. Dividing by $`2\sqrt2`$ to return to the actual lengths and cycling the labels yields

```math
\Delta\bigl(\|X\|,\|Y\|,\|Z\|\bigr)^{(5)}(0)
   =\frac{27G}{2}\,(m_3,0,-m_2).
```

The [exact polynomial check](endpoint.py) expands the Cartesian Newton equations directly in physical time. It treats the three gravitational parameters as indeterminates and allows a common velocity multiplier, whose cube multiplies the result. The [original Lean sharpness theorem](https://github.com/flyryan/three-body-lean/blob/33fb2df79e2735b10bd5cc2e5a9127f01dfde441/ThreeBody/SpatialSideSharp.lean) proves equality through four and disagreement at five. The explicit coefficient here is a separate calculation.
