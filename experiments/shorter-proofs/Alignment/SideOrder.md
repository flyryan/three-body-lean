# Which side is longest at the first alignment?

> **Experimental.** The ordinary comparison passed. Its standalone fresh replay stopped at a resource limit. See the [comparison table](../README.md#other-comparisons).

Fix positive masses and $`G>0`$. Release the three bodies from rest at the vertices of a scalene triangle in the plane. At a first alignment of three distinct bodies, the longest side joins the outer two. Can one read off the middle body from the initial triangle?

**If a largest mass lies opposite the side of intermediate length, all three lengths retain their strict order through the first alignment.** This alignment occurs in finite time, without a collision before it or at it. In particular the initially longest side predicts the middle body under this hypothesis. [Planar.launch](Launch.lean#L65)

For equal masses this covers every scalene triangle. For any other mass triple there is an open set of failures of the prediction. For example, set $`(m_1,m_2,m_3)=(1,2,3)`$ and put the particles at

```math
(\epsilon,2),\quad (-1,0),\quad (1,0).
```

For every sufficiently small positive $`\epsilon`$, side 12 is initially longest. At the first alignment side 13 is longest, so **body 2** is in the middle. The conclusion persists for all sufficiently small changes of all three initial positions, still from rest. No explicit radius for this open set is claimed.

## Proof

Choose labels so that, with directed sides

```math
a=q_3-q_2,\quad b=q_1-q_3,\quad c=q_2-q_1,
\qquad (x,y,z)=(|a|^2,|b|^2,|c|^2),
```

we have $`x<z<y`$ initially and $`m_3\ge\max(m_1,m_2)`$. Orient the determinant so $`S=[c,a]>0`$ at release. Write

```math
A=y-z,\qquad B=z-x,\qquad
p=[a,\dot a],\quad q=[b,\dot b],\quad r=[c,\dot c].
```

The two gaps satisfy the [first](Determinants.lean#L80) and [second](Determinants.lean#L89) identities

```math
\begin{aligned}
S\dot A-\dot S A &= (y+z)(-p)+x(q+r),\\
S\dot B-\dot S B &= (z+x)(-q)+y(r+p).
\end{aligned}
```

For the first, substitute $`b=-a-c`$, expand $`A=|a|^2+2a\cdot c`$ and differentiate. The second follows cyclically. The advantage of these formulas over differentiating $`A/S`$ and $`B/S`$ is that both identities still hold at $`S=0`$.

### No first tie

Put $`f_a=G/|a|^3`$, and similarly for $`b,c`$. The [relative acceleration](Determinants.lean#L137) gives the [angular rate](Determinants.lean#L154)

```math
\ddot a=-(m_2+m_3)f_a a+m_1(f_b b+f_c c),\qquad
\dot p=m_1(f_b-f_c)S,
```

and cyclically. As long as $`S,A,B>0`$, both $`u=f_a-f_c`$ and $`v=f_c-f_b`$ are positive. Collect the four terms from the right sides of the gap identities.

```math
\frac1S\frac{d}{dt}
\begin{pmatrix}-p\\-q\\q+r\\r+p\end{pmatrix} =
\begin{pmatrix}
m_1v\\
m_2u\\
(m_3-m_2)u+m_3v\\
m_3u+(m_3-m_1)v
\end{pmatrix}.
```

All four entries are [strictly positive](Comparison.lean#L41), even when two masses tie for largest. The four quantities start at zero. If a gap first vanishes at some ordinary time up to and including the first alignment, they are all positive there by the mean value theorem. The right side of the corresponding identity is positive. On the left, the gap vanishes, its derivative is nonpositive and $`S\ge0`$. This [contradiction](Comparison.lean#L92) excludes a first tie.

### Finite time and positive separation

Let $`R=[c,\dot a]`$. Expanding [its derivative](Determinants.lean#L179) gives

```math
S\dot R-R\dot S=
-\big((m_2+m_3)f_a+m_1f_b\big)S^2+pr-R^2 .
```

Since $`p<0`$ and $`r+p>0`$, the product $`pr`$ is negative. The [closing rate](Comparison.lean#L158) $`w=-R/S`$ starts at zero and satisfies $`\dot w>w^2`$. Once $`w>0`$, the function $`t+1/w(t)`$ decreases, so the interval of nondegenerate motion has finite length.

The shortest side cannot collapse first. Put $`L=G\sum_{i<j}m_i m_j`$ and $`\mu=m_2m_3/(m_2+m_3)`$. Completing the square for velocities 2 and 3 gives the [first inequality](Continuation.lean#L63) below. The [energy at release](Mechanics.lean#L172) is negative.

```math
\mu|\dot a|^2 \le \sum_i m_i|\dot q_i|^2
\le \frac{2L}{|a|},\qquad
|a| \ge \frac{\mu p^2}{2L}.
```

Here $`p^2\le |a|^2|\dot a|^2`$. At any fixed positive time before alignment, $`-p`$ supplies a positive lower bound for all its later values while the triangle persists. Thus all distances stay away from zero. Energy bounds the velocities and the finite time bound controls the positions. The [ordinary continuation argument](Continuation.lean#L211) now gives a first alignment with all three bodies distinct.

### Unequal masses

Relabel so $`m_3\ge m_1`$ and $`m_3>m_2`$. Start with $`(0,h),(-1,0),(1,0)`$, where $`h>\sqrt3`$. At release $`A=\dot A=0`$ and $`B=h^2-3>0`$. [Direct substitution](Launch.lean#L94) gives

```math
\ddot A=(m_3-m_2)x(f_a-f_b)>0.
```

Consequently $`S,A,B>0`$ for a short open interval after release. At a fixed time in this interval the four increasing quantities are positive and $`w>0`$. [Continuous dependence](Launch.lean#L140) preserves all these strict inequalities at that time and noncollinearity up to it. The proof above applies from this time onward.

Moving the apex to $`(\epsilon,h)`$ makes $`A(0)=-4\epsilon`$. The parameter $`u`$ in `short_tent` gives $`\epsilon=2u`$ because the base vector is $`(2,0)`$. For every sufficiently small positive $`\epsilon`$ we have $`x<y<z`$ initially and $`x<z<y`$ at alignment. Both inequalities at release are strict, so each such perturbation belongs to an [open set of counterexamples](Longest.lean#L56).

The bound $`h>\sqrt3`$ suffices for every such triple. The [previous sufficient bound](Longest.lean#L67), $`h^2>1+2m_3/m_1`$ with $`h>0`$, follows at once. No optimality of the new threshold is asserted.

## Scope

The proof gives the two [universal prediction](Longest.lean#L206) and [full-order](Longest.lean#L217) equivalences. The first quantifies over ordinary first alignments that occur. The second also asserts existence and strict order throughout for every scalene release. Each holds exactly for equal masses. The proof gives no classification for arbitrary unequal masses outside the sufficient condition, and makes no assertion about other force laws.

The [published statement and references](https://github.com/flyryan/three-body-lean/blob/33fb2df79e2735b10bd5cc2e5a9127f01dfde441/docs/FirstMiddle.md) give the relation to the equal-mass theorem and section 5.2 of *Dropping Three Bodies*. This separate planar comparison uses $`P,J,K`$ in Lean for $`p,q,r`$. The [determinant checks](side_checks.py) and [energy checks](energy_checks.py) test formulas independently and supply no premise of the Lean proof.
