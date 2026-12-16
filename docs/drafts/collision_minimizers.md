# Action, straight paths and the first lineup

[Subject index](README.md#starting-velocities-and-first-lineups) · [Reader’s guide](../Euler.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

See the [Lean statements](../ProofIndex.md) for the precise versions of the action and first-alignment results checked here.

A noncollinear triangle of three positive point masses determines exactly one action-minimizing motion to total collision at each energy $`h\ge0`$. At each prescribed duration $`T>0`$ there is also exactly one minimizing motion. In both problems it is the unique solution that stays noncollinear up to collision. With equal masses and zero energy, the nonconstant ejections from the positive equilateral pole fill the shape hemisphere without intersections before their first syzygy. Every point of the equator, including each binary point, is the first syzygy of exactly one such shape curve. A spectral condition specifies exactly when this coverage holds for unequal masses, and when a collinear Euler parabolic homothety is a free-time minimizer.

These statements address [Hsiang and Straume, Problem 41 and Conjecture 50](https://arxiv.org/pdf/math-ph/0608060#page=63) and the Euler question of [Moeckel, Montgomery and Sánchez Morgado](https://arxiv.org/abs/1705.00723). The proofs below are offered for review. The fixed-time existence context includes [Huang](https://doi.org/10.1007/s00205-011-0417-z) and [Montgomery and Yu, Theorems 1.3–1.4 and Remark 1.1](https://arxiv.org/pdf/2609.32088#page=2). The zero-spin matrix Riccati equation also occurs in work on brake orbits by [Link, Osburg, Scholz and Quaschner](https://arxiv.org/abs/2611.41774). The argument here uses convexity in the squared mutual distances to turn positivity of an auxiliary linear equation into a global action comparison.

## A quadratic form on the open arc

Work in the center-of-mass frame and reverse time so that total collision is the initial endpoint $`t=0`$. A syzygy means collinearity, including the limiting configuration at an isolated binary. Use mass-orthonormal relative coordinates. For masses $`m_1,\ldots,m_n`$, arrange the vectors $`\sqrt{m_i}q_i`$ as columns and restrict the resulting matrix to the orthogonal complement of $`(\sqrt{m_i})`$. Denote this $`d`$ by $`n-1`$ matrix by $`X`$. The vector $`b_{ij}`$ representing $`e_i/\sqrt{m_i}-e_j/\sqrt{m_j}`$ in that complement satisfies $`Xb_{ij}=q_i-q_j`$. Index these vectors by pairs $`a`$ and put $`c_{ij}=Gm_i m_j`$. We use

```math
 \begin{gathered}
 I=\|X\|_F^2,\quad K=\tfrac12\|\dot X\|_F^2,\quad
 U(X)=\sum_a c_a/|Xb_a|,\quad
 L(X)=\sum_a c_a b_a b_a^t/|Xb_a|^3,\\ \ddot X=-X L(X),\qquad E=K-U,\qquad
 \mathcal A(X)=\int_0^T(K+U)\,dt .
 \end{gathered}
```

Here $`t`$ in a superscript means transpose and the norm is Frobenius. Take a solution free of collisions on $`0<t<T`$ with finite action and $`X(0)=0`$. Terminal collisions are allowed. Define the quadratic form, summing the same form on rows,

```math
 \mathcal Q_X(Z)=\int_0^T\big(\|\dot Z\|_F^2-\mathop{\mathrm{tr}}\nolimits(Z L(X) Z^t)\big)\,dt .
```

The hypothesis will be $`\mathcal Q_X(Z)\ge0`$ for every smooth compactly supported $`Z`$ on the open interval.

There are two useful tests for this hypothesis.

**Full column rank.** If $`X`$ has full column rank on the open interval, positivity always holds. The constant antisymmetric angular momentum tensor vanishes. Indeed $`X(t)=o(\sqrt t)`$ by finite kinetic action, and $`\sqrt t\,\|\dot X(t)\|_F\to0`$ along a sequence approaching zero by integrability. Thus $`\dot X X^t`$ is symmetric. Its image lies in the image of $`X`$, and $`X^t`$ is onto. It follows that $`\dot X=X P`$ for a symmetric matrix $`P`$. Differentiation gives $`\dot P+P^2=-L(X)`$. Integration by parts on compact supports yields

```math
                \mathcal Q_X(Z)=\int_0^T\|\dot Z-ZP\|_F^2\,dt .
```

No bound on $`P`$ at either singular endpoint enters this identity.

**A perpendicular direction.** If the physical trajectory lies in a fixed proper linear subspace, nonnegativity is necessary for fixed-time action minimality. Give a row variation a spatial direction orthogonal to the subspace. Each squared pair distance then changes only to second order, and the second variation is exactly the displayed row form. Negative compact tests are legitimate because the support avoids collisions.

A Newtonian triple ejection regular up to its first syzygy has the required finite action. The identity $`I''=2K+2E`$ makes $`I-Et^2`$ convex. Its derivative at zero from the right is finite and nonnegative because $`I\ge0`$ and $`I(0)=0`$. Integrating gives finite kinetic action there. If the terminal syzygy is binary, the third body's acceleration stays bounded, and $`K=E+U`$ gives an inner relative speed $`O(r_{\rm pair}^{-1/2})`$. In Jacobi coordinates the inner contribution to $`I'`$ tends to zero and the outer contribution is bounded. Integrating the same identity gives finite action at that endpoint too.

## A global comparison, including singular endpoints

**Comparison lemma.** Suppose $`\mathcal Q_X\ge0`$ on compact tests. For any finite-action competitor $`Y`$ of the same duration with $`Y(0)=0`$ and $`Y(T)=sX(T)`$, $`s>0`$,

```math
 \mathcal A(Y)-\mathcal A(X)
 \ \ge\ \tfrac12(s^2-1)D+\tfrac12\mathcal Q_X(Y-sX),
 \qquad D=\int_0^T(2K-U)\,dt .
 \tag{1}
```

If $`s=1`$ and actions agree, then $`Y^tY=X^tX`$ at every time.

**Proof.** Positivity extends to $`H^1_0`$ by density. In detail the map $`Z\mapsto Z L^{1/2}`$ on compact tests is a contraction from the derivative norm to $`L^2`$. Its continuous extension is pointwise multiplication almost everywhere, by convergence on interior compact intervals. Also $`\int\mathop{\mathrm{tr}}\nolimits(X L X^t)=\int U(X)<\infty`$. Thus the polarized form $`\mathcal Q_X(X,Z)`$ is continuous on $`H^1_0`$ and vanishes there by the interior Newton equation and density. This step avoids evaluating singular endpoint velocities.

By strict convexity of $`r\mapsto r^{-1/2}`$ for positive *squared* lengths $`r`$,

```math
 U(Y)-U(X)\ \ge\ -\tfrac12\mathop{\mathrm{tr}}\nolimits(Y L(X)Y^t-X L(X)X^t).
```

Apply this inequality under the integral. Put $`Z=Y-sX\in H^1_0`$ and expand the resulting difference of quadratic forms. The cross term vanishes, giving (1). Equality in the potential comparison requires equality of all squared distances almost everywhere, hence everywhere by continuity. These determine the Gram matrix in centered coordinates by polarization. $`\square`$

In particular $`X`$ minimizes for its own duration. If its columns are independent in the interior, two minimizing paths with the same endpoint have the same Gram matrix there. They have zero angular momentum by the endpoint argument. They solve the same first-order equation $`\dot X=X P`$, because $`\dot H=P H+H P`$ with $`H=X^tX>0`$ determines symmetric $`P`$ uniquely. After one constant orthogonal alignment at one regular time they coincide. With a full-rank endpoint the alignment fixes the entire plane of motion pointwise. With a rank-one endpoint in a fixed plane it can also be reflection about the line of bodies. Prescribing the oriented hemisphere removes that ambiguity. This reasoning applies to minimizing paths by the interior collision-avoidance theorem recalled below.

## Varying the duration

Let $`X`$ have energy $`h\ge0`$ and satisfy the form hypothesis. Put $`\mathcal A_h=\mathcal A+hT`$. For a competitor $`\widetilde Y`$ of duration $`\widetilde T`$ to the same endpoint, dilate space by $`s=(T/\widetilde T)^{2/3}`$ and time by $`s^{3/2}`$, yielding $`Y`$ of duration $`T`$. Then $`\mathcal A(Y)=\sqrt s\,\mathcal A(\widetilde Y)`$, $`D=\int(K+h)>0`$ and $`\mathcal A(X)=2D-3hT`$. Formula (1) gives

```math
 \sqrt s\,[\mathcal A_h(\widetilde Y)-\mathcal A_h(X)]
 \ \ge\ \tfrac D2(s^2+3-4\sqrt s)
      +hT(s^{-1}+2\sqrt s-3).
 \tag{2}
```

Both parentheses are nonnegative by arithmetic and geometric means, with equality only at $`s=1`$. Thus the duration is unique. Every subarc minimizes $`\mathcal A_h`$ also with duration free, by replacement in the whole path.

For the convention in [Hsiang and Straume, equations (7)–(9)](https://arxiv.org/pdf/math-ph/0608060#page=5), $`J_1=\int K\,dt`$ at fixed $`h`$. On every such competitor $`2J_1=\mathcal A_h`$. Thus an energy-$`h`$ minimizer of $`\mathcal A_h`$ is admissible and minimizes precisely their action. Equivalently, pointwise $`K+U+h\ge\sqrt{2(U+h)}\|\dot X\|_F`$ with equality at $`K=U+h`$. Along a rectifiable configuration curve of finite Jacobi length use $`dt=d\ell/\sqrt{2(U+h)}`$, where $`d\ell`$ is mass arclength. This time is finite for a bounded curve because $`U`$ is bounded below there. The parametrization extends to a collision endpoint by taking the limit of the integrals. The direct fixed-energy identity already suffices for the motion problem.

## Noncollinear endpoints and Problem 41

**Theorem A.** In the planar or spatial three-body problem, prescribe a noncollinear terminal triangle $`X_T`$ with its placement fixed. There is exactly one minimizing path from total collision for each $`T>0`$, and exactly one with duration free for each $`h\ge0`$ in $`\mathcal A_h`$. These are, respectively, the unique ejections of the specified duration or energy that do not encounter a syzygy. Reversing time answers [Problem 41](https://arxiv.org/pdf/math-ph/0608060#page=63) with lower bound zero.

**Proof.** A finite-action trial always exists, even for a nonzero collinear or binary endpoint. For example choose an isometry $`O`$ from the two-dimensional relative-coordinate space into physical space with $`O^tX_T`$ positive semidefinite by polar decomposition. With $`u=t/T`$, take

```math
                   X(u)=[u(1-u)]^{2/3}O+u X_T .
```

Each distance is at least $`[u(1-u)]^{2/3}|b_a|`$. The derivative is square integrable. The direct method gives a minimizer by weak compactness of bounded $`H^1`$ sequences, uniform subsequential convergence, lower semicontinuity of the kinetic term and Fatou's lemma for the potential. For duration free, small $`T`$ costs at least $`\|X_T\|_F^2/(2T)`$. If $`R`$ is the largest mass radius on a path then $`\mathcal A\ge R^2/(2T)+\kappa T/R`$, with $`\kappa=G(\sum_{i<j}m_i m_j)^{3/2}/\sqrt{\sum m_i}`$ by the weighted power-mean inequality. This grows at least as a positive constant times $`T^{1/3}`$ for large $`T`$. Rescaling to $`[0,1]`$ therefore gives compactness in duration as well. Variation of the duration at a minimizer gives $`- \int K+\int U+hT=0`$, hence its constant energy is $`h`$.

[Marchal's theorem, as presented by Chenciner](https://arxiv.org/abs/math/0304449), excludes interior collisions for a fixed-endpoint action minimizer in dimension at least two. In particular every minimizing path above satisfies Newton's equation on the open interval. If it has an interior syzygy, reflect the entire preceding portion in the line of bodies (rotate by a half-turn about that line in space). This is another minimizer, which must be smooth at the join. All velocities therefore lie on the line. Uniqueness of the regular equation keeps the motion on that line, contradicting the endpoint. The minimizer is full rank throughout the open interval. Every full-rank ejection has the form positivity proved above and hence minimizes by (1) and, when appropriate, (2). The equality case proves uniqueness. $`\square`$

The same argument applies to a nondegenerate simplex of $`n`$ bodies in dimension at least $`n-1`$, for $`n\ge3`$. A proper span at an interior time admits an orthogonal map fixing that span and negating its orthogonal complement. The reflected join forces all velocities to remain in the span. This includes tetrahedra in three dimensions. For finite action at total collision only the convexity argument at zero is needed when the other endpoint is full rank.

## A sharp spectral test for homothetic motions

Normalize a central configuration $`X_*`$ to $`\|X_*\|_F=1`$. Put $`U_*=U(X_*)`$ and $`L_*=L(X_*)`$, so $`X_*L_*=U_* X_*`$. The expanding homothety $`X(t)=r(t)X_*`$ has

```math
           \dot r^2=2h+2U_*/r,\qquad L(X(t))=L_*/r^3 .
```

For $`h\ge0`$, $`r^3\ge(9U_*/2)t^2`$ with asymptotic equality at zero, and exact equality throughout for $`h=0`$.

**Theorem B.** If $`\lambda_{\max}(L_*)\le 9U_*/8`$, every prefix from collision of this homothety minimizes $`\mathcal A_h`$ with duration free. If there is a perpendicular physical direction to the configuration, this condition is also necessary. In particular, for each collinear Euler configuration in the planar three-body problem it is necessary and sufficient for parabolic free-time minimality, including equality.

**Proof.** For a compactly supported scalar test $`f`$, completing the square in $`f'-f/(2t)`$ gives $`\int f'^2\ge\int f^2/(4t^2)`$. The spectral bound implies $`L(X(t))\preceq\mathrm{Id}/(4t^2)`$. Hence the form is nonnegative and (2) proves the global comparison. For strict violation, take a unit eigenvector of the largest eigenvalue, and vary in a perpendicular spatial direction. On a sufficiently small interval the corresponding coefficient exceeds $`(1/4+\epsilon)/t^2`$. For $`a<t<a e^b`$ use

```math
 f(t)=\sqrt t\,\sin\big(\pi\log(t/a)/b\big),
 \qquad
 \frac{\int f'^2}{\int f^2/t^2}=\frac14+\frac{\pi^2}{b^2}.
```

Extend by zero. Take $`b`$ large, then $`a`$ small, and approximate in $`H^1`$ by smooth compact tests within the region of strict violation. The second variation is negative. This argument also works at infinity if the coefficient exceeds that threshold there. $`\square`$

For an Euler configuration the occupied eigenvalue is $`U_*`$. The second eigenvalue is larger, as follows by differentiating the potential on the trace-one Gram disk toward its interior equilateral minimum. The condition in Theorem B is the nonspiraling side of the second-variation threshold of [Moeckel, Montgomery and Sánchez Morgado, Lemma 1](https://arxiv.org/pdf/1705.00723#page=3). The key step for sufficiency is the nonlinear global comparison (1). For outer masses one and middle mass $`m`$, use positions $`-1,0,1`$ on the line. Before normalizing, the two nonzero mass-weighted force eigenvalues are $`G(m+1/4)`$ and $`G(m+2)`$. The ratio is unchanged by scaling. The free-time condition is exactly $`m\ge55/4`$. For equal masses the ratio is $`12/5`$, and the coefficient of the destabilizing $`t^{-2}`$ term is $`8/15`$.

## The first equator map

The planar shape sphere records a labelled triangle up to translation, proper planar rotation and positive scale. On a closed hemisphere its coordinate is the trace-one Gram matrix $`X^t X/I`$. The two copies of this disk are distinguished by the sign of $`\det X`$ and glued on the rank-one circle. In particular there are three binary points on that circle. Denote the positive equilateral shape by $`p`$. For equal masses it is the north pole. Ejection arcs are taken up to the Newtonian similarity $`X(t)\mapsto cX(t/c^{3/2})`$ and rotations. These preserve zero energy. The constant equilateral shape, the common initial pole and wholly rectilinear motions are distinguished from the nonconstant arcs below.

**Theorem C.** Suppose that for each of the three Euler orderings the unoccupied eigenvalue of $`L_*`$ is strictly greater than $`9U_*/8`$. At zero energy every nonconstant ejection from $`p`$ reaches the equator in finite positive time. The arcs up to and including their first equator points have no intersections other than $`p`$, and every equator point is reached by exactly one arc. They also cover every point of the open positive hemisphere other than $`p`$ exactly once. In particular this proves the assertion of [Hsiang and Straume, Conjecture 50](https://arxiv.org/pdf/math-ph/0608060#page=71) for equal masses. For unequal masses the stated strict spectral condition is necessary for full equator coverage.

**Compact limit argument.** We detail the two ends needed in the proof. With $`r=\sqrt I`$, take $`dt=r^{3/2}\,d\tau`$, $`Y=X/r`$, $`v=\sqrt r\,\dot r`$, $`w=Y'`$ and $`\mathcal U=U(Y)`$, where prime denotes $`\tau`$ differentiation. For zero energy,

```math
 r'=rv,\quad v'=\tfrac12\|w\|_F^2,\quad
 v^2+\|w\|_F^2=2\mathcal U,\qquad
 w'=-\tfrac12 vw+Y[(v^2/2-v')\mathrm{Id}-L(Y)] .
```

The sign is outward. Indeed $`I''=2K>0`$ and $`I'(0+)=0`$ since finite action gives $`I=o(t)`$. Multiplying $`I''\ge2\kappa/\sqrt I`$ by $`I'`$ gives $`v\ge\sqrt{2\kappa}`$. Near zero $`v`$ is bounded above by its value at an ordinary time. Since $`r'=rv`$, the initial end is $`\tau=-\infty`$.

If $`v`$ stays bounded at an end with infinite $`\tau`$ length, $`\int\|w\|^2\,d\tau`$ is finite there by monotonicity. The normalized shape stays away from all binary shapes on a sufficiently late portion of that end. To see this, $`\|w\|\ge1`$ in a small neighborhood of the binary set by the energy equation. A whole infinite tail in it would have infinite integral. Each passage between its boundary and a smaller closed neighborhood costs at least their positive distance in $`\int\|w\|^2`$, so there cannot be infinitely many such passages. On the resulting compact regular set all derivatives in the equations are bounded. Uniform continuity gives $`w\to0`$, then $`w'\to0`$ by the bounded second derivative. Hence every accumulation shape is central, satisfying $`Y L(Y)=\mathcal U Y`$.

There are only four central Gram matrices. The full-rank equation forces the equilateral shape since the three matrices $`b_a b_a^t`$ are independent and $`\sum c_a b_a b_a^t=G(\sum m_i)\mathrm{Id}`$. For each ordering on a line the normalized shapes make an open arc on the centered mass circle. Each positive gap $`d`$ satisfies $`d''=-d`$ in the circle angle, so $`(1/d)''=1/d+2(d')^2/d^3>0`$. The potential diverges at both ends of the arc and has a single critical point. Thus connectedness of the accumulation set implies convergence of the Gram matrix. Writing a star for this limit, $`v\to\sqrt{2U_*}`$ and

```math
        r^3/t^2\ \longrightarrow\ 9U_*/2,\qquad
        t^2 L(X)\ \longrightarrow\ 2L_* /(9U_*).
```

The first limit follows from $`d(r^{3/2})/dt=3v/2`$. The second uses only the limiting pair distances. For a trajectory with $`\mathcal Q_X\ge0`$ the limit cannot be Euler under the strict spectral hypothesis, by the compact logarithmic test in Theorem B. The test is on the auxiliary quadratic form and needs no assumption about physical rotations of the limiting line.

**No missing ejections.** If a nonconstant ejection from $`p`$ never met the equator, it would exist for all $`t>0`$. On a finite interval a finite singular end requires a distance tending to zero along a sequence by ordinary continuation. Total collision is excluded by increasing $`I`$. With size bounded below, whenever one pair is sufficiently close the other two distances are bounded below uniformly. The third body's acceleration is bounded there and binary continuation gives a limiting equator point. More explicitly, choose a fixed small close-pair threshold. Each complete excursion from the threshold to half of it costs a fixed positive time before reaching the half threshold by the energy speed bound in that band. Thus only a final single pair could become singular at a finite end. Its relative speed is $`O(r_{\rm pair}^{-1/2})`$, so $`r_{\rm pair}^{3/2}`$ is Lipschitz and the limiting configuration exists.

Every finite prefix is a free-time minimizer by (1)–(2). For endpoints of mass radius one the polar trial above in unit time has action bounded uniformly in the endpoint. By scaling, the minimum at radius $`r`$ is at most $`C\sqrt r`$ for a fixed $`C`$. On the ejection the action to time $`t`$ is $`2D=I'(t)=2\sqrt r\,v`$. Hence $`v`$ stays bounded even as $`r\to\infty`$. The identity $`r'=rv`$ gives infinite forward $`\tau`$ length. The compact limit argument forces the equilateral limit also at infinity. Both end limits of $`v`$ are therefore $`\sqrt{2\kappa}`$. Monotonicity gives $`w=0`$ identically, a contradiction.

**No missing boundary points.** Prescribe any nonzero collinear endpoint, even a binary, in a fixed plane. Minimize $`\mathcal A_0`$ with duration free as in Theorem A. If there is an interior syzygy the reflection argument makes the whole motion collinear. It then has a perpendicular physical direction, so $`\mathcal Q_X\ge0`$ by the second-variation test. Its initial limit would be Euler, which the compact limit argument forbids. The arc is thus full rank at every interior point, has $`\mathcal Q_X\ge0`$, and starts at an equilateral shape. Reflection if necessary chooses the positive hemisphere. The prescribed point is its first syzygy. The same reasoning at a noncollinear endpoint gives coverage of the open hemisphere.

**Uniqueness.** If two arcs meet at a shape, scale them to equal endpoint size and rotate to align the labelled triangles. Every prefix to a first syzygy, including one ending in a binary, has the full-rank factorization on its open interval. By (1)–(2) both prefixes minimize, have the same duration and have identical Gram paths. Hence their oriented shape curves agree. At an interior meeting ordinary uniqueness gives the same continuation to the first syzygy. A return to the positive pole is impossible by comparison with the equilateral homothety. A self-intersection away from the pole would give equal $`v`$ at two different times because $`v`$ is invariant under similarity. On a nonconstant solution $`v`$ increases strictly, since constancy on an interval would force a homothety by the equations. This also shows that the result is independent of the choice of parametrization. The shape length to the first syzygy is finite. At the initial end use the local hyperbolic estimate below, and at a terminal binary use finite kinetic action and radius bounded away from zero.

For the converse, if one Euler eigenvalue is at or below the threshold, its homothety minimizes by Theorem B. A noncollinear first-hit arc to that same endpoint would also minimize. Equality in (1) would make its Gram path collinear throughout. Thus that equator point is missing. $`\square`$

For the initial length estimate, quotient by rotations near the full-rank equilateral shape. The trace-one Gram entries are smooth local coordinates and zero angular momentum gives a positive smooth kinetic metric there. The potential has positive definite Hessian in these coordinates since the squared lengths are linear and independent. At $`E=0`$ eliminate $`v`$ by the positive energy square root. Linearization in a shape Hessian eigenmode of eigenvalue $`\alpha>0`$ gives $`\lambda^2+(\sqrt{2\kappa}/2)\lambda-\alpha=0`$, with two real nonzero roots of opposite sign. Equivalently this follows by projecting the displayed $`w'`$ equation onto the tangent space of the unit mass sphere perpendicular to rotation. The unstable manifold theorem gives exponential convergence of the orbit and shape velocity as $`\tau\to-\infty`$, hence finite length. See [Moeckel, Montgomery and Sánchez Morgado](https://arxiv.org/abs/1705.00723) for the collision coordinates and linearization.

## Continuity at the binary directions for equal masses

For equal masses one also obtains a topological parametrization. Let $`a=\det Y>0`$ in the chosen plane. It starts at $`1/2`$ and decreases strictly to zero along each of these arcs. Indeed $`wY^t`$ is symmetric and traceless, and $`\mathop{\mathrm{tr}}\nolimits(Y^tY)=1`$ gives $`\det w=-a\|w\|_F^2`$. Differentiating yields

```math
 a''+\tfrac12 va'+(\mathop{\mathrm{tr}}\nolimits L(Y)-2\mathcal U+4\|w\|_F^2)a=0 .
```

For equal mass $`m`$, the mean of the three normalized squared distances is $`1/m`$ and $`|b_a|^2=2/m`$. Therefore $`\mathop{\mathrm{tr}}\nolimits L(Y)-2\mathcal U\ge0`$ by the negative covariance of a positive number and its power $`-3/2`$, strictly unless all distances agree. The derivative of $`\sqrt r\,a'`$ is negative on the nonconstant arc, and its limit at the initial end is zero. This proves strict descent.

Normalize the equator endpoints to radius one. The value of the zero-energy free-duration minimum is continuous, even at binaries. Here is a direct modulus. Between two distinct configurations at mass distance $`\delta`$, take the affine chord in $`0\le u\le1`$ plus $`\delta [u(1-u)]^{2/3}Z`$, with $`Z`$ a matrix of independent standard real normal entries, in duration $`\delta^{3/2}`$. The expected kinetic integral is $`O(\sqrt\delta)`$. For each nonzero $`b_a`$, $`Zb_a`$ is a nondegenerate planar Gaussian. Its expected inverse distance from any specified point is uniformly bounded, by the bounded density on a unit disk and the estimate one outside. Scaling gives an expected potential integral $`O(\sqrt\delta)`$ also. Thus a connector of cost $`O(\sqrt\delta)`$ exists. Concatenation in both directions proves continuity.

Choose endpoint representatives continuously in a neighborhood of any given equator point. Minimizing paths with these endpoints, parametrized on the unit time interval, are compact in the uniform topology by the action and duration bounds. More precisely every sequence has a uniformly convergent subsequence with convergent positive durations. Lower semicontinuity and continuity of the minimum force each limit to be minimizing. Theorem C gives the same positive-hemisphere Gram path for every such limit. The point at which an arc reaches any fixed area $`0<a<1/2`$ therefore varies continuously with its equator endpoint by strict monotonicity. This gives a continuous bijection of the equator onto each such latitude circle, hence a homeomorphism. The first hit at a binary is included by compactness. It does not require a transverse zero of the signed area there.

The longitude at the pole used by [Hsiang and Straume, Section 8](https://arxiv.org/pdf/math-ph/0608060#page=71) gives the same circle of choices. In the two coordinates $`u=(H_{11}-H_{22},2H_{12})`$ for the normalized mass Gram matrix $`H=Y^tY`$, $`|u|^2=1-4a^2`$. At equal masses a cyclic permutation acts by a rotation through $`120`$ degrees up to choice of sign. The potential Hessian and the kinetic metric at the pole, both invariant symmetric forms, are therefore scalar. On the two-dimensional unstable manifold the reduced field is $`u'=\lambda u+O(|u|^2)`$ with one common positive $`\lambda`$. The unstable eigenspace projects invertibly onto the shape coordinates by the displayed quadratic for $`\lambda`$. In polar coordinates $`\rho'=\lambda\rho+O(\rho^2)`$ and $`\theta'=O(\rho)`$. Thus $`d\theta/d\rho`$ extends smoothly to zero by dividing both numerator and denominator by $`\rho`$. The unique solutions from $`\rho=0`$ identify the limiting longitudes homeomorphically with any small latitude. Composing with the preceding homeomorphism gives the first-contact map in that parametrization, including the binary directions.

## Which configurations are minimizing?

[Maderna's Definition 1.1 and the question following it](https://arxiv.org/pdf/1308.5578#page=3) distinguish $`\mathcal M_0`$, the configurations minimizing the potential on the unit mass sphere, from $`\mathcal M`$, the central configurations whose parabolic ejections minimize the action with duration free. Theorem B gives the entire second set for Newtonian three-body motion in the plane or space. It consists of the equilateral configurations and exactly the Euler configurations passing the spectral test. For comparison, [Ou and Portaluri](https://arxiv.org/abs/2410.04374) study the Morse index of homothetic solutions. A zero index alone would not imply a global action inequality.

[Moeckel's Theorem 3](https://par.nsf.gov/servlets/purl/10142537#page=21) already gives the full $`m\ge55/4`$ result, including equality, for equal outer masses at zero energy within the isosceles subsystem. The [closing discussion on page 24](https://par.nsf.gov/servlets/purl/10142537#page=24) asks about unrestricted competitors in the plane and in higher dimensions. In the equal-outer-mass case the restricted comparison transfers to arbitrary spatial competitors. Put $`x=(q_1-q_3)/2`$ and $`y=q_2-(q_1+q_3)/2`$. Replace these Jacobi vectors by $`|x|e_1,|y|e_2`$ in a fixed orthonormal frame aligned with the terminal line. This preserves endpoints on the homothetic segment from zero and decreases kinetic action weakly. The outer separation is unchanged and convexity gives

```math
      |x+y|^{-1}+|x-y|^{-1}\ge 2(|x|^2+|y|^2)^{-1/2}.
```

The instability side of the $`55/4`$ threshold also appears explicitly in [the partial-collision index analysis, Corollary 7.8](https://arxiv.org/pdf/2612.03843#page=45). Theorem B treats arbitrary masses, unrestricted competitors and every energy $`h\ge0`$.

Take outer masses one and middle mass fourteen. The eigenvalue ratio is $`64/57<9/8`$. The Euler configuration is in $`\mathcal M`$ and has strictly larger potential than the equilateral configuration at the same inertia. In particular it is outside $`\mathcal M_0`$. The angular minimum in a line ordering varies continuously with the masses by strict angular convexity and the implicit function theorem. The strict inequality thus persists on an open set containing triples of distinct masses. This rules out generic uniqueness modulo isometries for **minimizing** configurations in this setting. It leaves Iturriaga's question about **minimal** configurations untouched. Read for unrestricted mass ratios and prescribed endpoints, the Euler nonminimality assertions in [Hsiang and Straume, Remarks 35–36](https://arxiv.org/pdf/math-ph/0608060#page=62) would exclude this example. The explicit form comparison gives a way to check the distinction.

For a fully unequal example place masses $`(1,m,2)`$ at $`(-1,0,x)`$ before centering. The equation for equal relative acceleration multipliers is

```math
 x^3(x^2+3x+3)+m(x^3-1)(x+1)^2-2(1+3x+3x^2)=0 .
```

There is one positive root by the coefficient signs. With $`G=1`$ the occupied multiplier is $`\mu=m+1+2/(1+x)^2-2/x^2`$ and the trace is $`m+1+(m+2)/x^3+3/(1+x)^3`$. At $`m=21`$ the root lies between $`1.025`$ and $`1.026`$, giving $`\mathop{\mathrm{tr}}\nolimits L/\mu-1`$ between $`1.1205`$ and $`1.1240`$. At $`m=20`$ the root lies between $`1.026`$ and $`1.027`$, giving a ratio between $`1.1270`$ and $`1.1305`$. The first is minimizing and the second fails the test.

For arbitrary rational masses the decision routine (`euler_minimizers.py`) clears positive denominators in the centrality and threshold equations. Each polynomial has one simple positive root by its coefficient signs. A polynomial greatest common divisor detects coincidence of those positive roots by its signs at zero and infinity. Otherwise rational bisection separates the roots. Exact controls (`verify_collision_minimizers.py`) construct thirteen rational gap ratios on the threshold, test changes of the middle mass on both sides, reconstruct the force spectrum in the original body coordinates and check the algebra in (1)–(2). These tests do not substitute for the compactness or density arguments.

## Extension to other homogeneity exponents

The comparison also explains the threshold for an attractive potential $`U=\sum c_a |X b_a|^{-\alpha}`$ with $`0<\alpha<2`$. Use $`L=\alpha\sum c_a b_a b_a^t/|Xb_a|^{2+\alpha}`$. The same proof of (1) applies with $`D=\int(2K-\alpha U)`$, since the tangent inequality is now for the power $`-\alpha/2`$. Write $`\beta=1-\alpha/2`$. Dilation scales time by $`s^{1+\alpha/2}`$ and action by $`s^\beta`$. On an energy-$`h`$ orbit $`D=\beta\mathcal A_h(X)+\alpha hT`$. The lower bound corresponding to (2), with $`s^\beta`$ on the left, becomes

```math
 \mathcal A_h(X)\big[1-s^\beta+\tfrac\beta2(s^2-1)\big]
 +hT\big[s^{-\alpha}-1+\tfrac\alpha2(s^2-1)\big].
```

Both brackets are nonnegative by the tangent inequalities for powers of $`s^2`$. For an expanding homothety, $`r^{2+\alpha}\ge(2+\alpha)^2 U_*t^2/2`$ with asymptotic equality at zero. Its action near zero is finite since $`2\alpha/(2+\alpha)<1`$. The sharp test with a perpendicular direction is therefore

```math
             \lambda_{\max}(L_*)\le (2+\alpha)^2 U_*/8.
```

Without a perpendicular direction the inequality is still sufficient. In dimension $`d\ge n-1`$ this gives a complete spectral criterion for central configurations of $`n`$ bodies. Indeed either a perpendicular direction exists, or the central matrix has full column rank and $`L_*=\alpha U_*\mathrm{Id}`$, which automatically passes the test.

## A direct calibration for the spectral bound

There is also a proof of sufficiency by one scalar function on configuration space. Let $`\Pi`$ be the orthogonal projection in the relative column space onto the row space of the normalized central configuration $`X_*`$. There $`L_*`$ acts by $`\alpha U_*`$. Set

```math
  A=\|X\Pi\|^2,\quad B=\|X(\mathrm{Id}-\Pi)\|^2,\quad
  g=(2+\alpha)/4,\qquad r^2=A+gB+\epsilon,\quad P=A+g^2 B
```

with $`\epsilon>0`$. The tangent inequality for the potential at $`rX_*`$ gives, for $`\lambda=\lambda_{\max}(L_*)`$,

```math
 U(X)\ge\frac{(1+\alpha/2)U_*}{r^\alpha}
          -\frac{\alpha U_* A+\lambda B}{2r^{2+\alpha}}
       \ge\frac{U_* P}{r^{2+\alpha}} .
```

The second step is just $`(2+\alpha)g-2g^2=(2+\alpha)^2/8`$ and the spectral hypothesis. Define

```math
   S_\epsilon(X)=\int_0^r\sqrt{2h+2U_*u^{-\alpha}}\,du .
```

This is finite near zero for $`\alpha<2`$ and smooth in $`X`$ for $`\epsilon>0`$. Since $`P\le r^2`$,

```math
               \tfrac12\|\nabla S_\epsilon\|^2
          =(h+U_*r^{-\alpha})P/r^2\le h+U(X).
```

Integrating $`\langle\nabla S_\epsilon,\dot X\rangle\le K+U+h`$ proves a lower bound by the endpoint difference of $`S_\epsilon`$ for any absolutely continuous competitor. Take $`\epsilon\downarrow0`$. The expanding homothety attains the limiting difference by the radial energy equation, even for a segment starting at zero. This comparison works between any two ordered radii on the ray and for every duration of the competitor. In the Newtonian Euler case the square of the auxiliary radius is simply $`A+3B/4+\epsilon`$.

## Why the first syzygy matters

Theorem A cannot omit the condition on intervening syzygies. With equal masses and zero energy choose a nonbinary equator endpoint in Theorem C. The crossing there is transverse. In fact the area equation has regular coefficients and a solution with $`a=a'=0`$ there would have to vanish on the preceding arc. Continue the ejection a short time past the crossing and reverse. The resulting collapse from a noncollinear triangle has an earlier line-up. From this same triangle Theorem A supplies a different velocity giving a direct collapse at the same energy. It separately supplies a different velocity giving a direct collapse in the same duration. The two direct comparison velocities need not coincide.

The same ambiguity at a prescribed energy holds at every $`h>0`$ for suitable starting triangles. Fix an ordinary point before the transverse crossing. As $`h`$ increases from zero the direct energy minimizers to that point converge to the unique zero-energy minimizer. Indeed the duration and action bounds are uniform, a zero-energy competitor gives the limiting upper bound, and compactness gives the limiting lower bound. Endpoint velocities converge by regularity on a short final interval with bounded force. Ordinary continuation of these trajectories preserves a nearby transverse crossing. This proves the assertion for small positive $`h`$, and Newtonian similarity changes positive energies by any positive factor.

In a verified example (`verify_two_histories.py`) use $`G=m_i=1`$ and initial vertices $`(0,0),(1,0),(1/2,1/10)`$, with center velocity zero. At energy zero the two certified incoming motions satisfy

| Motion | Vertical velocity of third vertex | First line-up before collapse | Collapse time |
|:--|--:|--:|--:|
| Direct | $`(0.27733,0.27735)`$ | None | $`(0.15759479,0.15759480)`$ |
| One line-up | $`(-0.53249,-0.53245)`$ | $`(0.10646,0.10648)`$ | $`(0.15328,0.15330)`$ |

The computation starts with the verified direct energy bracket. Uniqueness and reflection combined with exchange of the base masses force exact isosceles symmetry. Continue backward from the given triangle, denoting the horizontal base length by $`x`$ and the signed height by $`y`$. The interval computation keeps $`x>0.9`$ throughout and proves the sign of the height derivative. After one zero of $`y`$, opposite strict signs bracket a zero of $`y+x/10`$. At that point reflect the height and multiply lengths by $`1/x`$, velocities by $`\sqrt x`$, and elapsed times by $`x^{-3/2}`$. After translation this gives exactly the prescribed triangle, even though the root time is known only by an enclosure. The two velocity intervals are disjoint. The identity at the root, and preservation of zero energy under similarity, are essential to the comparison.
