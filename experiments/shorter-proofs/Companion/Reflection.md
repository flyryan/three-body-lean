# The second equilateral motion

> **Experimental.** Ordinary check only. The sharpness assertion here assumes existence of maximal motions. See the [comparison table](../README.md#other-comparisons).

Fix three positive labelled masses and $`G>0`$. Suppose a maximal motion $`q(t)`$ starts at $`P`$ with velocity $`V`$. Write $`e(A)=(a(A),b(A),c(A))`$ for the cyclic differences of a triple and $`\overline A`$ for its mass centre. Assume that for all three edges $`x=a,b,c`$ the values

```math
\|x(P)\|^2=S>0,\qquad x(P)\cdot x(V)=H,\qquad \|x(V)\|^2=K
```

are independent of the edge. Define the alternating form

```math
d(A,B)=a(A)\cdot b(B)-a(B)\cdot b(A).
```

Suppose $`d(P,V)\ne0`$. How can one construct a second motion with the same three distances and opposite circulation directly from $`q`$?

Let $`W=2(H/S)P-V`$. This preserves all three radial products and squared speeds. It reverses $`d(P,V)`$. No fixed orthogonal transformation with a common translation and drift can therefore take $`(P,V)`$ to $`(P,W)`$.

## A linear reflection of configuration space

Put $`B=W-V`$, $`b_0=\overline B`$, and denote the constant triple $`(z,z,z)`$ by $`\Delta z`$. Define

```math
\beta(A)=\frac{d(P,A)}{d(P,V)},\qquad
T A=A+\beta(A)(B-\Delta b_0).
```

The companion is

```math
q_*(t)=Tq(t)+t\Delta b_0.
```

Indeed $`\beta(P)=0`$ and $`\beta(V)=1`$, so this gives the prescribed initial data. The map $`T`$ fixes constant triples and preserves the centre of every triple. Moreover $`\beta(B-\Delta b_0)=-2`$, hence $`T^2=1`$.

Where does this reflection preserve lengths? The [invariance argument](../SideLaw/Argument.md) puts the edges of both $`q(t)`$ and $`\dot q(t)`$ in the span of $`e(P),e(V)`$. Whenever $`e(A)=i e(P)+j e(V)`$, the alternating form gives $`\beta(A)=j`$ and

```math
e(TA)=i e(P)+j e(W).
```

Consequently each edge of both $`A`$ and $`TA`$ has squared length $`i^2S+2ijH+j^2K`$. The same calculation applies to the velocities. In particular the two motions have the same internal kinetic energy and potential. An interior binary collision would make all three distances vanish and is therefore impossible.

## Why the centre term matters

For an equilateral configuration of side $`r>0`$, direct summation of Newton's forces gives

```math
F(A)=-\frac{G(m_1+m_2+m_3)}{r^3}\,(A-\Delta\overline A).
```

The reflection commutes with this force on the span just described. It fixes $`\Delta\overline A`$, preserves $`\overline A`$ and preserves $`r`$. Linearity gives $`\ddot q_*=T\ddot q=F(q_*)`$. The last equality also uses translation invariance.

Replacing $`B-\Delta b_0`$ by $`B`$ gives the same distances but the wrong acceleration in general. The prescribed change in centre velocity must enter through a linear function of time.

## Why both motions exist for all time

The projected angular momentum has a useful exact expression. Write $`X=a(P),Y=b(P)`$ and let $`I`$ be the moment of inertia about the mass centre. With $`J`$ the angular momentum about that centre,

```math
2\,J\cdot(X\times Y)=-I\,d(P,V).
```

To see this, put $`U=a(V),Z=b(V)`$. The equal lengths and equal radial products give

```math
X\cdot Y=-S/2,\qquad X\cdot Z+U\cdot Y=-H.
```

Taking the scalar product of $`X\times U`$ with $`X\times Y`$ gives $`S(U\cdot Y)+HS/2=-Sd(P,V)/2`$. The cyclic permutations give the same answer since the three cyclic edge cross products coincide and $`d`$ is cyclic. The pair formula for $`J`$ gives each of these three terms weight $`m_i m_j/\sum m_i`$. The sum of the same weights times $`S`$ is $`I`$. The calculation uses only the lengths and radial products. The equality of the squared speeds is needed earlier to keep the triangle equilateral.

The right-hand side is nonzero. The global-time clause of the [maximal motion theorem](https://github.com/flyryan/three-body-lean/blob/33fb2df79e2735b10bd5cc2e5a9127f01dfde441/ThreeBody/Spatial.lean#L18) gives $`D=\mathbb R`$ for the given motion. Its companion has the same domain by construction. It has no binary collisions, and any competing solution with its initial data agrees with it by ordinary uniqueness. Indeed, at a possible first loss of agreement, continuity would give the same ordinary positions, where velocities are continuous too. Uniqueness then extends the agreement, in either time direction.

The construction uses one given maximal trajectory. No existence theorem for arbitrary initial data enters this argument.

## Independent controls

[reflection.py](reflection.py) compares the transformation with direct Cartesian force sums using rational coordinates and cancelling the common denominator $`r^3`$. With four mass triples, six label orders, two scales and two senses of rotation, all 480 force comparisons pass. Removing the centre correction preserves the distances in the 384 tests with $`j\ne0`$ and fails the force equation in all 384. In 80 of 96 tests outside the span of edge triples, the reflection changes at least one length. These controls test the algebra on selected states. They do not prove the universal statement.

The moment test independently computes $`J`$ as the sum of particle moments less the moment of the centre. All 288 projected identities pass, including 144 with different squared speeds. Of 432 controls with unequal radial products, 324 violate the identity. The equal-rate hypothesis cannot simply be dropped.
