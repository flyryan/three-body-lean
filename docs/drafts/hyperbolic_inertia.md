# Three distinct escape velocities

[Subject index](README.md#reading-the-motion-from-its-size) · [Reader’s guide](../SizeRecords.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

In this section the three masses may all be unknown. We use the full centered moment of inertia $`I`$ in physical units and assume only that $`G>0`$ is given. Work in the plane or in three-space. Planar data can also be viewed in three-space. We use the analytic continuation at isolated binaries, up to a possible triple collision.

**Theorem (escape rigidity).** Suppose one motion goes to complete hyperbolic escape, meaning that all three limiting velocities are distinct. Suppose those limiting velocities, considered as three points with the same masses, do **not** form a central configuration. Then the inertia trace on any ordinary open time interval of this motion determines the masses and the entire relative motion. The only choices are a simultaneous permutation of the labels and a common orthogonal change of frame. Absolute translation and center velocity are unobservable. The comparison is against **any** other ordinary three-body motion, without advance knowledge of its energy, angular momentum or final behavior.

There is no genericity condition on the position offsets at infinity. In particular collinear velocity triples other than the Euler configurations are allowed. The result is separate from the open-set field calculation in [joint recovery](mass_inertia.md). It gives a dynamical sufficient condition for uniqueness even without testing any denominator in that calculation.

We prove also a finite version at infinity. Following the notation below, the first 81 Taylor coefficients (degrees 0 through 80) of each of $`U_0,U_1,U_2,U_3`$, together with $`K,H_0,L_0`$, suffice for comparison among complete hyperbolic motions under the same noncentral hypothesis on the reference. These are coefficients in a power-log expansion. They are not 81 ordinary derivatives at a finite time. The bound is chosen for a uniform proof, without a claim of optimality.

## What a matching trace forces at infinity

Use mass-orthonormal centered Jacobi coordinates, so a configuration $`X`$ has two columns in physical space, $`I=|X|^2`$ in the Frobenius norm and $`T=|\dot X|^2/2`$. For each unordered pair $`i`$ fix a direction and let $`b_i`$ be the column in the two-dimensional Jacobi space such that $`X b_i`$ is its relative vector. Use the positive potential and acceleration

```math
 U(X)=\sum_i\frac{w_i}{|X b_i|},\qquad w_i=G m_jm_k,\qquad
 F(X)=\nabla U(X)=-\sum_i \frac{w_i X b_i b_i^\top}{|X b_i|^3}.
```

Here $`j,k`$ are the two vertices of edge $`i`$. The Jacobi basis is free up to an orthogonal matrix. In mass-weighted body coordinates the edge directions come from $`e_j/\sqrt{m_j}-e_k/\sqrt{m_k}`$, all perpendicular to the center vector $`(\sqrt{m_j})_j`$. Consequently they are pairwise nonparallel, no two are orthogonal, and

```math
  |b_i|^2=\frac{m_j+m_k}{m_jm_k},\qquad
  \sum_i\frac{m_jm_k}{M} b_i b_i^\top=1,\qquad M=\sum_j m_j .      \tag{HI1}
```

In hyperbolic escape one has the Chazy expansion

```math
       X(t)=At+B\log t+C+O(\log t/t),\qquad B=-F(A),
```

where $`A b_i\ne0`$ for all three edges. For the analytic form of the expansion see [Duignan, Moeckel, Montgomery and Yu, Theorem 4.1](https://arxiv.org/pdf/1910.05871#page=12). Only finite-order asymptotics are needed. Indeed $`X/t\to A`$ gives $`X''=O(t^{-2})`$, then $`X=At+O(\log t)`$ and $`X''=F(A)t^{-2}+O(t^{-3}\log t)`$. Integrating twice gives the stated expression and a definite $`C`$. Substituting each resulting approximation into the force and integrating the error twice gains a power of $`t^{-1}`$ up to logarithms, since the force derivative is $`O(t^{-3})`$ there. This also gives expansions to arbitrary finite order by elementary induction.

The trace has coefficients

```math
  I(t)=K t^2+2H_0t\log t+2\langle A,C\rangle t
                          +L_0\log^2 t+O(\log t),
 \quad
 K=|A|^2=2E,\quad H_0=\langle A,B\rangle=U(A),\quad L_0=|B|^2 .
```

The noncentral condition is exactly

```math
                        K L_0>H_0^2 .                              \tag{HI2}
```

It is thus a property visible in the scalar signal.

Suppose the traces agree on an ordinary open interval. They agree along the reference up to arbitrarily large positive times. Here are the continuation details. At an isolated binary $`I''=4E+2U`$ is unbounded on the ordinary approach, so an ordinary continuation of the other motion there is impossible. The two isolated binaries must be simultaneous, even if their labels are unknown. On each side of such an encounter the regularized positions are analytic in the real cube root of $`t-t_b`$, since the analytic binary clock has a zero of order three in its increment. Equality on the incoming side thus gives equality on the outgoing side. A triple collision would require $`I=0`$, impossible on the reference segment. The finite-endpoint alternative and isolation away from triples follow from [binary continuation and the stopping alternative](collision_event_decidability.md) and the [spatial clock](spatial_certificate_continuation.md). This proves the continuation assertion.

For any matching motion with energy $`E_*`$, the potential satisfies $`U_*=U+2(E-E_*)`$. Thus $`E_*\le E`$. If the inequality were strict, the potential would tend to a positive constant. All distances would be bounded below and at least one would be bounded above at each late time. Since $`I\sim Kt^2`$, exactly one pair can remain within such a bound and its label is fixed eventually by continuity. Its Jacobi column is bounded. The outer Jacobi column $`Z`$ has length asymptotic to $`\sqrt K\,t`$ and

```math
                         Z''=-c Z/|Z|^3+O(t^{-4}),\qquad c>0 .
```

Indeed the bounded binary's dipole cancels about its center. This equation gives $`Z=a t+b\log t+c_0+O(\log t/t)`$ with $`b`$ parallel to $`a`$, by the same two integrations. The bounded column contributes $`O(1)`$ to inertia. The coefficients would give equality in (HI2). This rules out strict inequality of energies. Now $`U_*=U=O(t^{-1})`$ forces every gap to be at least a positive multiple of $`t`$. The accelerations are integrable, limiting velocities exist and all are distinct. We can therefore compare two complete hyperbolic expansions.

## Reading the power-log coefficients

Set $`y=1/t,\ z=(\log t)/t`$ and write

```math
  Y=X/t=\sum_{j\ge0} y^j Y_j(z),\qquad
  U(Y)=\frac{t}{2}(I''-4E)=\sum_{j\ge0} y^j U_j(z).
```

Each monomial $`y^jz^k`$ has a distinct ordered pair of powers of $`1/t`$ and $`\log t`$, so these coefficients are fixed by the trace. Inner products of complex continuations below are bilinear. With $`\mathcal D=y\partial_y+(z-y)\partial_z`$ the equations are

```math
        (\mathcal D^2-\mathcal D)Y=yF(Y),\qquad
        Y_0=A+Bz,\qquad Y_1(0)=C .
```

Let $`D_j=j+z\partial_z`$, use a prime for $`z`$ differentiation, and interpret negative indices as zero. For $`j\ge1`$ the recurrence is

```math
 (D_j^2-D_j)Y_j=(2D_j-1)Y_{j-1}'-Y_{j-2}''
                                      +[y^{j-1}]F(Y).              \tag{HI3}
```

In particular $`(zY_1)''=(F(Y_0)-F(A))/z`$. For $`j\ge2`$ each coefficient is obtained by division by $`(j+k)(j+k-1)`$ at degree $`k`$ in $`z`$. These equations define analytic germs at $`z=0`$ at each fixed $`j`$, either by integration or by the coefficient divisors. They also follow from the finite asymptotic induction above. No exchange of an infinite series with a collision limit is needed.

Define positive weights, normalized pair directions, and matrices

```math
 R_i=|A b_i|,\quad p_i=w_i/R_i,\quad u_i=b_i/R_i,\quad
 H_i=p_i u_i u_i^\top,\qquad H=\sum_i H_i,\qquad B=A H .
```

The leading potential is

```math
       U_0(z)=\sum_i p_i Q_i(z)^{-1/2},\qquad
       Q_i(z)=|(A+Bz)u_i|^2,\qquad Q_i(0)=1 .                      \tag{HI4}
```

Group equal $`Q_i`$ together, writing $`p_g,H_g`$ for the sums over the group. The trace determines all distinct polynomials $`Q_g`$ and their total weights $`p_g`$. A nonreal root occurs with its conjugate and fixes that polynomial by normalization. Its term and weight are isolated by continuation around the root. A real root gives a square $`(1+\alpha z)^2`$ and a simple pole in the potential. These terms are read by their poles. A constant polynomial gives the remaining constant. Positivity prevents cancellations within groups. There is also a finite-coefficient justification below.

## Reconstructing the limiting velocities and masses

Let $`S=A^\top A`$. Then the four numbers $`\mathop{\mathrm{tr}}\nolimits(S H^j)`$ for $`j=0,1,2,3`$ are known. The first three are $`K,H_0,L_0`$. The last is the quadratic coefficient of $`\sum_g p_g Q_g`$. Write the numbers as $`m^{[j]}`$ for this paragraph. The equations

```math
 m^{[2]}=a m^{[1]}-b m^{[0]},\qquad
 m^{[3]}=a m^{[2]}-b m^{[1]}
```

determine $`a=\mathop{\mathrm{tr}}\nolimits H,\ b=\det H`$ by (HI2). The matrix $`H`$ is positive definite. It has distinct eigenvalues $`\lambda,\mu`$ since otherwise $`B`$ would be proportional to $`A`$. Choose their order and use the corresponding orthonormal Jacobi basis. Put

```math
 S=\begin{pmatrix}d_1&c\\ c&d_2\end{pmatrix},\qquad
 l_1=1+\lambda z,\quad l_2=1+\mu z .
```

The equations $`d_1+d_2=K,\ \lambda d_1+\mu d_2=H_0`$ determine both diagonal entries. They are positive by (HI2).

For each group expand the known polynomial uniquely as

```math
      p_g Q_g=D_g l_1^2+2C_g l_1 l_2+E_g l_2^2,\qquad
      D_g=d_1 H_{g,11},\quad C_g=c H_{g,12},\quad E_g=d_2 H_{g,22}. \tag{HI5}
```

The three basis polynomials are independent since $`\lambda\ne\mu`$. An individual $`Q_i`$ has $`D E>0`$ in this expansion unless its Jacobi direction is an eigenaxis. At most one direction can be an eigenaxis by (HI1).

* If $`c\ne0`$ the expansion of a normalized square determines the entire rank-one matrix $`u_i u_i^\top`$ when $`c`$ is given. Thus no two edges can give the same polynomial, since they are nonparallel. At least two of the $`C_g`$ are nonzero. From any such group recover $`c^2=d_1d_2 C_g^2/(D_g E_g)`$. Choose the sign by reflecting a Jacobi axis. Now (HI5) recovers all three $`H_i`$. This includes collinear limiting velocities, for which $`c^2=d_1d_2`$.
* If all $`C_g`$ vanish, necessarily $`c=0`$. Each normalized square determines the absolute values of the two entries of $`u_i`$, leaving at most the choice of relative sign. At most two edges can therefore give this square. If there are three distinct groups, each unknown off-diagonal entry has magnitude $`\sqrt{H_{g,11}H_{g,22}}`$. Their sum is zero. With three nonzero magnitudes the largest must equal the sum of the other two. With two nonzero they must be opposite. Thus only a common change of sign is possible, again a Jacobi reflection.
* With two groups one is a singleton $`s`$ and the other a pair $`p`$. The off-diagonal entries of $`H_s,H_p`$ sum to zero, and $`H_p`$ is positive definite. Hence the singleton is the group with **smaller** product $`H_{g,11}H_{g,22}`$. Determine the off-diagonal entries up to a common sign. The two directions in the pair can now be written $`u_\pm=(a,\pm b)^\top`$, with $`a,b>0`$ known. Their weights are determined by $`p_++p_-=p_p`$ and $`ab(p_+-p_-)=H_{p,12}`$. In particular the two weights agree if the singleton lies on an eigenaxis.

This determines all individual rank-one forms. With $`S`$ recovered, $`A`$ is determined up to a physical orthogonal map. Let $`\xi_i`$ be a unit vector along the range of $`H_i`$. The three forms $`\xi_i\xi_i^\top`$ are linearly independent, since a binary quadratic form vanishing on three distinct lines is zero. Solve

```math
                  1=\sum_i \alpha_i \xi_i \xi_i^\top .
```

By (HI1), $`\alpha_i=(m_j+m_k)/M`$. Thus the mass fraction of the opposite body is $`1-\alpha_i`$. This argument uses all three lines and requires no advance labels. Once the fractions are known, set $`b_i^0`$ along the recovered line with the length given by (HI1) for total mass one. We have $`b_i=\pm b_i^0/\sqrt M`$, so

```math
              p_i=\frac{G M^{5/2} (m_j/M)(m_k/M)}{|A b_i^0|}.
```

This fixes $`M`$ uniquely. Independent signs of edge representatives have no physical effect. For example choose two edges leaving one vertex, with their signs fixed by their positive inner product in the mass frame. Their difference fixes the third up to its sign. A common sign can be absorbed by spatial inversion. The scalar products are fixed by the mass fractions, since the recovered lines arose from a physical realization. After choosing labels the limiting physical velocities are therefore fixed up to congruence.

## Position offsets when the polynomials are distinct

Write $`C_\parallel`$ for the projection of the two columns of $`C`$ on the physical span of $`A`$ and $`C_\perp`$ for the rest. By (HI3), $`Y_1=C+`$ a known matrix with columns in that span. The part of $`U_1`$ depending on $`C`$ is

```math
         -\sum_i p_i\,\langle Y_0 u_i,C u_i\rangle Q_i^{-3/2}.       \tag{HI6}
```

For distinct squares the affine numerator of each term is determined separately. At a nonreal root use continuation. At a double real root a nonzero affine numerator cannot remove a pole of order three. A remaining polynomial term is then determined too.

If $`A`$ is of rank one, this recovers the parallel components, since $`A u_i\ne0`$ and two of the $`u_i`$ are independent. If $`A`$ is of rank two, the vectors $`A u_i,B u_i`$ are independent except for an eigenaxis. At least two edges thus give the full projections, also determining $`C_\parallel`$. From (HI3) the parallel component of $`Y_2`$ depends only on $`C_\parallel`$. Indeed a perpendicular displacement has zero first variation of each squared length at $`Y_0`$, so the force derivative preserves the perpendicular space. The part of $`U_2`$ still unknown is

```math
                      -\tfrac12\sum_i p_i |C_\perp u_i|^2 Q_i^{-3/2}.
                                                                    \tag{HI7}
```

This gives all three quadratic values and hence $`C_\perp^\top C_\perp`$. An orthogonal map on the perpendicular space is the only freedom left.

## The two-group case

Now $`c=0`$ and $`A`$ has rank two. Choose physical axes such that the in-plane part of $`A`$ is $`\mathop{\mathrm{diag}}\nolimits(\sqrt{d_1},\sqrt{d_2})`$. Use the already reconstructed common axes for both motions. For affine functions of $`z`$, (HI6) determines

```math
        \mathop{\mathrm{tr}}\nolimits(H_g Y_0^\top C)
       =\sqrt{d_1}l_1\, C_{1,\bullet} H_g e_1
        +\sqrt{d_2}l_2\, C_{2,\bullet} H_g e_2                     \tag{HI8}
```

for each group $`g=s,p`$. If $`H_{s,12}\ne0`$, the two vectors $`H_s e_i,H_p e_i`$ are independent for each $`i`$. Their sum is an eigenvalue times $`e_i`$, and the first has nonzero other component. Thus we recover both in-plane rows of $`C`$.

Suppose instead $`H_{s,12}=0`$. Both group matrices are diagonal, and the singleton is on one axis. The pair is symmetric and $`p_+=p_-`$. The two corresponding bodies have equal masses. Indeed reflecting one Jacobi axis permutes the two lines and fixes the singleton, so uniqueness of the decomposition of the identity gives equal fractions for the corresponding opposite vertices. In the physical equations this symmetry permits simultaneous reflection of one Jacobi axis and the corresponding physical axis, keeping $`A`$ fixed. To verify that it is an allowed congruence, the label swap acts as reflection perpendicular to the singleton edge direction in Jacobi space. The other reflection differs by a common inversion.

Here (HI8) gives the diagonal of $`C_\parallel`$. Write its unknown off-diagonal entries as $`u=C_{12},v=C_{21}`$. The forced part of $`Y_1`$ is diagonal in the plane. The diagonal part of $`Y_2`$ is independent of $`u,v`$, by the same reflection symmetry of the force derivative at $`Y_0`$ and (HI3). Put

```math
          P(z)=\sqrt{d_1}l_1 u+\sqrt{d_2}l_2 v .
```

In $`U_2`$ the two terms of the pair with denominator $`Q_p^{5/2}`$ involve
$`\langle Y_0 u_\pm,Y_1 u_\pm\rangle=L(z)\pm ab P(z)`$ with $`L`$ known. More explicitly, writing
$`L_i=\langle Y_0u_i,Y_1u_i\rangle`$ and
$`D_i=|Y_1u_i|^2+2\langle Y_0u_i,Y_2u_i\rangle`$, the formula is

```math
                 U_2=\sum_i p_i\left(-\frac{D_i}{2 Q_i^{3/2}}
                              +\frac{3 L_i^2}{2 Q_i^{5/2}}\right).
```

On subtracting the two motions the terms with denominator $`Q_g^{3/2}`$ have **constant** grouped numerators. This follows from diagonality of $`H_g`$, the common diagonal of $`Y_1,Y_2`$ and the constant off-diagonal and perpendicular entries of $`Y_1`$. The other difference is a nonzero multiple of the difference of $`P^2`$ divided by $`Q_p^{5/2}`$. The pair polynomial has two simple nonreal roots, since $`a,b>0`$ and $`\lambda\ne\mu`$. At either root $`z_*`$ we conclude that the two values $`P(z_*)^2`$ agree. The real-linear map $`(u,v)\mapsto P(z_*)`$ is invertible onto $`\mathbb C`$ since $`l_1/l_2`$ is a real nonconstant fractional linear map. Thus $`(u,v)`$ agrees up to common sign, which is the allowed simultaneous reflection. We have again aligned $`C_\parallel`$.

In either case denote the remaining difference of perpendicular Gram matrices by $`D`$. Equation (HI7) gives only

```math
                \mathop{\mathrm{tr}}\nolimits(D H_s)=\mathop{\mathrm{tr}}\nolimits(D H_p)=0.
                                                                    \tag{HI9}
```

A third coefficient is needed in the argument because the two squares of the pair coincide.

## Resolving the missing perpendicular component

Assume for contradiction that $`D\ne0`$. Set

```math
  H(z)=H_s Q_s^{-3/2}+H_p Q_p^{-3/2},\qquad
  J_D=\sum_{i\in p}p_i (u_i^\top D u_i) u_i u_i^\top .
```

The singleton has $`u_s^\top D u_s=0`$. The two weighted differences in the pair sum to zero by (HI9). Neither is zero because the forms of all three lines span the symmetric matrices. Hence $`J_D`$ has zero diagonal and **nonzero** off-diagonal entry.

Let $`W`$ be the difference of the parallel parts of $`Y_3`$. Write $`Y_{2,\perp}=C_\perp T`$ for either motion. In equations involving the variable $`z`$, $`T`$ denotes this matrix. The recurrence (HI3) gives

```math
  (z^2 T)''=-H(z),\qquad
  (z^3 W)''=\tfrac32 z\,Y_0 J_D Q_p^{-5/2}.
                                                                    \tag{HI10}
```

For the second equation, all parallel terms through $`Y_2`$ already agree. The only change in the parallel force at second order comes from the change of perpendicular squared lengths in the reciprocal cubes. Expanding the potential to third order now gives

```math
 \begin{aligned}
 \Delta U_3={}&-\langle Y_0 H(z),W\rangle
             -\mathop{\mathrm{tr}}\nolimits(D T H(z))\\ &+\tfrac32 Q_p^{-5/2}\langle Y_0 J_D,Y_1\rangle .
 \end{aligned}                                                    \tag{HI11}
```

In the last term only the common parallel part of $`Y_1`$ contributes.

If $`H_{s,12}=0`$ then $`T`$ is diagonal, $`W`$ has only off-diagonal entries in the plane and $`D`$ has zero diagonal by (HI9). The first two terms vanish. The last is a nonzero constant times $`P(z)Q_p^{-5/2}`$, forcing $`u=v=0`$. In that case the unknown off-diagonal entry of the perpendicular Gram matrix can be reversed in sign by the same label reflection, without changing $`C_\parallel`$. In three-space the perpendicular space has dimension one, so the diagonal fixes the magnitude of this entry. In the plane there is no perpendicular space. This resolves the case, including a possible zero normal column.

Suppose $`H_{s,12}\ne0`$. Now both quadratics have simple nonreal roots and the root pairs are disjoint. Both $`T`$ and $`W`$ are algebraic in $`z`$ by (HI10). In fact $`z^2T`$ is a sum of multiples of the two square roots and affine terms, since $`(\sqrt Q)''`$ is a nonzero multiple of $`Q^{-3/2}`$. Similarly $`z^3W`$ is a matrix polynomial of degree at most two divided by $`\sqrt{Q_p}`$, plus affine terms. The second derivatives of $`P_2/\sqrt Q`$ with $`\deg P_2\le2`$ span the quadratics divided by $`Q^{5/2}`$. The map takes values there by differentiation, or by the $`O(z^{-3})`$ estimate at infinity. It is injective since no nonzero such ratio is affine.

If $`\Delta U_3=0`$, (HI11) would make $`\langle Y_0 J_D,Y_1\rangle`$ algebraic. Write $`Z=z Y_1`$. By (HI3),

```math
                        Z''=(F(Y_0)-F(A))/z .
```

Continue around one root of $`Q_s`$ alone and back near zero. On this sheet the right side has a simple pole at zero with residue $`2 A H_s`$. Integrating twice, $`Z`$ acquires the term $`2 A H_s z\log z`$ in addition to a regular germ. Its contribution to $`\langle Y_0 J_D,Y_1\rangle`$ has nonzero logarithmic coefficient, since at zero

```math
                \langle A J_D,A H_s\rangle
                       =(d_1+d_2) (J_D)_{12} H_{s,12}\ne0 .
```

This contradicts algebraicity. Hence $`D=0`$ in this last case as well.

Equal perpendicular Gram matrices give congruence by an orthogonal map fixing the span of $`A`$. Thus the two Chazy parameters $`A,C`$ agree after the allowed changes. They determine the motion. Indeed the difference of two such solutions tends to zero along with its derivative, and its second derivative is bounded by $`c t^{-3}`$ times the norm of the difference on a common sufficiently late tail. Twice integrating from infinity bounds the tail supremum by itself times $`c/(2t)`$. It vanishes for large $`t`$. Ordinary uniqueness and analytic binary continuation complete the proof.

## How many asymptotic coefficients were used

For completeness we justify the cutoff 80. A nonzero linear combination of $`m`$ analytic germs of the form $`P_i Q_i^{-\beta_i}`$ with $`\deg P_i\le d_i`$, $`\deg Q_i\le2`$, $`Q_i(0)=1`$ has order of vanishing at most

```math
               \sum d_i+\tfrac32 m(m-1)+m-1                       \tag{HI12}
```

when $`\beta_i`$ are fixed half-integers here. Pass to an independent subset. The Wronskian is not identically zero, as follows by taking a basis with different leading Taylor orders. Factor $`Q_i^{-\beta_i-m+1}`$ from its columns. In derivative row $`k`$ numbered from zero the polynomial degree in column $`i`$ is at most $`d_i+2(m-1)-k`$. This gives the claimed degree bound on the determinant before adding $`m-1`$. Replacing a column with the nonzero combination can lower its order by at most $`m-1`$ in the derivatives and preserves the determinant up to a nonzero constant for a suitable column.

At most six constant-numerator terms are compared in (HI4), so order 50 suffices. For (HI6) at most six terms with numerator degree at most one suffice, giving 56. For (HI7) the constant numerators suffice. In the symmetric case with unknown $`u,v`$ the difference at second order uses just two constant terms and a quadratic numerator over the pair power. Once $`C_\parallel`$ is aligned, apply (HI7). At third order the diagonal case of (HI11) has only an affine numerator.

For the remaining case put

```math
                R=\left(z Q_p^{5/2}\Delta U_3\right)''' .
```

This is in the four-sheeted field generated by $`\sqrt{Q_s},\sqrt{Q_p}`$ over $`\mathbb C(z)`$. Indeed the last term in the differentiated expression uses only $`Z''`$ and $`Z'''`$ since $`Y_0`$ is affine. The other two terms are already algebraic before differentiation. The following counts give a uniform bound on all sheets.

* At $`z=0`$ the pole order is at most five. Before taking three derivatives the first two terms after multiplication have poles at worst of order two from $`zW`$ or $`zT`$. In the last term $`Z''`$ has at worst a simple pole and $`Z'''`$ a double one.
* At a root of $`Q_s`$ the pole exponent in $`z-z_*`$ is at most $`9/2`$. At a root of $`Q_p`$ it is at most $`5/2`$. For the first two terms use (HI10), the factor $`Q_p^{5/2}`$, $`H(z)=O((z-z_*)^{-3/2})`$ and the possible inverse square root in $`W`$ only at a pair root. For the last use the pole exponents $`3/2,5/2`$ for $`Z'',Z'''`$.
* At infinity $`T=O(z^{-1})`$ and $`W=O(z^{-2})`$. The first two terms before differentiation and after multiplication are $`O(z^2)`$. Three derivatives give no pole there. The differentiated last term also has no pole by the formula for $`Z''`$.

If $`R\ne0`$, its product over all four sign choices is a nonzero rational function. Its only possible poles away from zero are at the four roots, of total order at most $`2\cdot18+2\cdot10=56`$. If $`\Delta U_3`$ vanishes through degree 80, $`R`$ vanishes to order at least 79 on the original sheet. The product then vanishes to order at least $`79-3\cdot5=64`$ at zero, impossible. Thus $`R=0`$. The undifferentiated product $`z Q_p^{5/2}\Delta U_3`$ is a quadratic or lower and its initial coefficients vanish, so $`\Delta U_3=0`$. This proves the finite version.
