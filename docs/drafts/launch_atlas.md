# Isolating possible launches

[Subject index](README.md#earlier-lineups-and-exact-decisions) · [Reader’s guide](../ResearchMap.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

<details>
<summary>Definitions and results used below</summary>

* [A · Action, straight paths and the first lineup](collision_minimizers.md)
* [J · Counting launches at nonnegative energy](all_collapses.md)
* [K · How the number of launches changes](collapse_count.md)
* [N · Deciding collapse by a deadline](finite_clock.md)
* [P · Returns near collision with unequal masses](unequal_returns.md)
* [Q · Computing a path stopped at collapse](solution_operator.md)
* [S1–S4 · Excluding an earlier lineup](shape_barrier.md)
* [S5–S8 · Starting at a triple collision](ejection_chart.md)

</details>

A test for an individual orbit and a search over all possible starting velocities are different problems. Here the input is a noncollinear labelled triangle, the three positive masses, $`G>0`$, the center velocity and the energy $`h\ge0`$ after removing center motion. We seek **every** velocity giving a first total collision in the future. We allow line-ups and regularized binaries in any order. All claims about effective computation in this section use real inputs given by certified approximations to arbitrary precision.

**Theorem S.** The following operations are possible.

1. An ordinary algorithm produces a finite collection of monic polynomials in one real velocity coordinate, with computable analytic coefficients in the other. Their real roots, on specified intervals, give exactly the answer. It also gives computable formulas for each corresponding time and trajectory up to the total collision. It uses no equality test on a real number to produce this representation.
2. At **every regular placement** of Theorem J an ordinary algorithm terminates with the exact integer count, disjoint isolating boxes and computable velocities and times. The certificate also holds on a neighborhood of the input. The algorithm can discover regularity. It does not need a promise in order to make a sound declaration. These inputs form an open dense set of full measure for each choice of masses, gravity and nonnegative energy.
3. At **all** inputs two successive finite batches of exact zero tests suffice for a finite list of individual velocities and analytic arcs of velocities, including their endpoints. Each test is a single $`\mathrm{LPO}`$ question, as in Theorem N. The algorithm determines the exact finite count or declares a continuum. There are no arcs at $`h=0`$. For $`h>0`$ we give no example with an arc. If the two local equations below have differential of rank at least one at every solution and the fiber is finite, one finite batch suffices. This includes ordinary folds.
4. A uniform computable integer count without any equality operation is impossible, already at zero energy for one fixed choice of masses. This concerns arbitrary real names. No undecidability conclusion for inputs given as finite tuples of rational numbers follows.

The polynomial degrees and numbers of tests are obtained during the search. These are termination results. A cost useful in practice needs additional estimates. The shooting example and the two-dimensional exclusion calculation give explicit, faster tests in a particular case.

## A local graph with no restriction on the mass ratios

We first construct a computable analytic tail. In the notation of (S5) put $`z=n-p`$, $`w=W_{12}`$, $`a=\sqrt{1-|n|^2}`$ on the upper hemisphere. Reflection handles the other hemisphere. Use

```math
 W_3=-n\cdot w/a,\qquad
 u=\left(2(V+k)-|W|^2/4\right)^{-1/2}.
```

All these expressions, including the reciprocal gap factors, are analytic on a computable complex neighborhood of $`z=w=k=0`$. In complex variables squared norms in these formulas are extended bilinearly. Normalize the last radius of the tail to one by similarity. At $`s=\log(r/r_{\rm last})\le0`$ take $`k=k_0 e^s`$. The angular equation for $`(z,w)`$ has linear part

```math
 z'=u_0w,\qquad w'=4u_0(\mathrm{Id}-pp^t)H z-w/2 ,
 \quad
 H=\tfrac34\sum c_i\beta_i\beta_i^t,\quad u_0=(2\kappa)^{-1/2}.
```

It vanishes at $`z=w=0`$ for every sufficiently small $`k`$.

Use the two matrices

```math
 R_\pm=-\tfrac14\mathrm{Id}\ \pm\ \sqrt{\tfrac1{16}\mathrm{Id}+4u_0^2(\mathrm{Id}-pp^t)H}.
```

The square root is the positive spectral one. Both matrices are self-adjoint in the $`H`$ inner product. The eigenvalues of $`R_+`$ are positive, those of $`R_-`$ negative. The square root needs no eigenvector choices even at equal masses. For the matrix $`C`$ under the root one can use
$`(C+\sqrt{\det C}\,\mathrm{Id})/\sqrt{\mathop{\mathrm{tr}}\nolimits C+2\sqrt{\det C}}`$.
In the coordinates $`z=x+y`$, $`u_0w=R_+x+R_-y`$ the equations are

```math
 x'=R_+x+f(x,y,k),\qquad y'=R_-y+g(x,y,k),
```

where $`f,g`$ vanish at $`x=y=0`$ and their first derivatives in $`x,y`$ vanish there at $`k=0`$.

For a prescribed disk displacement $`z_0`$ at $`s=0`$ iterate the equations

```math
 \begin{split}
 \mathcal Y(s)&=\int_{-\infty}^s e^{R_-(s-v)}g(x(v),y(v),k_0e^v)\,dv,\\ \mathcal X(s)&=e^{R_+s}(z_0-\mathcal Y(0))
      -\int_s^0 e^{R_+(s-v)}f(x(v),y(v),k_0e^v)\,dv .
 \end{split}                                                     \tag{S9}
```

Take the supremum in $`s`$ of the larger of the two Hermitian $`H`$ norms. Compute $`\gamma>0`$ below the smallest expanding and contracting rates in absolute value. Each kernel has norm at most $`e^{-\gamma|s-v|}`$ in its integration direction. Choose a closed ball of small radius $`b>0`$ and a bound on $`|k_0|`$ such that each nonlinear term has Lipschitz constant below $`\gamma/8`$ there. This is a terminating search by interval differentiation about zero, for instance after a Cholesky change of variables. The constant terms in $`x,y`$ vanish identically. For $`\|z_0\|_H<b/2`$ the displayed map sends the ball strictly inside itself and contracts by at most $`1/4`$. It preserves the space of continuous pairs tending to zero at $`-\infty`$. Thus the solution decays there.

All iterates from zero are computable on compact time intervals to prescribed absolute accuracy. For an improper integral truncate sufficiently far to the left using the exponential kernel bound, and on the remaining interval use ordinary quadrature. Bounds on the first time derivatives follow from the integral equations at each iterate. The geometric iteration error then gives effective convergence. Uniform holomorphic iteration on the parameter disks gives analytic dependence, computable derivatives on smaller disks by Cauchy's formula and explicit bounds. Only the spectral split between growing and decaying modes was used. No nonresonance assumption is needed.

The value of $`w`$ at zero is a computable analytic function $`\Omega(n,k_0)`$. The duration from ejection to the section is

```math
       r_{\rm last}^{3/2}\int_{-\infty}^0 e^{3s/2} u(s)\,ds ,
```

also computable and analytic there. The lift solves the zero-spin equations, keeps its orientation and has finite action by bounded $`V,u`$ and the radial clock. It is therefore the unique direct solution at that placement and energy by Theorem A. The construction works at every mass ratio, even when the first two exponents coincide or are resonant. In particular the finite series test (S6) is an optional computational method.

## Two equations on a compact velocity disk

For a noncollinear placement only planar, centered, zero-angular-momentum data need be considered. Take an orthonormal basis of the two-dimensional tangent plane of the oriented shape sphere at the given shape. Choose it in any certified open coordinate chart. Write $`(P,Q)`$ for the components of the shape speed $`W`$ in this basis, **in the reversed, outgoing direction**. The radial speed of any solution has the outgoing sign and satisfies

```math
 d=V-(P^2+Q^2)/8\ge\kappa,\qquad
 v=\sqrt{2(d+hr)}.
```

The fixed placement then determines the full velocity by the horizontal formula following (S8). These formulas are nonsingular even at the boundary $`d=\kappa`$. Choose a closed rational square with the entire disk strictly in its interior. A neighborhood where $`d<\kappa`$ can be discarded. Where $`d>\kappa/2`$, the starting state is analytic.

At every actual solution, follow the incoming motion for a finite time to an ordinary point with $`d<\kappa+\delta`$ as in (S3), strict contraction of the size, and $`n,k_0`$ in the small domains of (S9). Such points exist by the direct-tail limit. One may take a rational physical time. Every nearby starting velocity also reaches this ordinary section, with the indicated strict properties. More precisely this is evaluation at a fixed elapsed time in a neighborhood of the given orbit. Analyticity through any earlier isolated binary follows by using the polynomial regularized flow and only inverting the clock at the ordinary evaluation point. All the local maps have computable complex bounds. For the flow one can cover a finite real prefix by small complex Picard boxes with strict inclusion and Lipschitz bounds, using the analytic initial lift on an open chart. At the end use a scalar contraction for the complex clock inverse about a rational approximation with a strictly positive real clock rate. These are open tests and a sufficiently fine local subdivision succeeds. One can also use analytic differentiation of the resulting compositions. This procedure never asks if some intermediate clock derivative vanishes.

Write the section shape speed in the ejection sense, reflecting the entire section if needed. The two equations on the starting rectangle are

```math
                  F(P,Q)=W_{12}-\Omega(n,k_0)=0 .               \tag{S10}
```

Every match collapses, by joining the regularized trajectory to the direct solution. Every nearby collapsing state matches, because the remaining motion must be direct by (S3). The duration is the chosen physical time plus the displayed tail integral. The initial data are in the domain of the finite-lifetime algorithm of Theorem Q whenever (S10) holds.

At every noncollapsing state a strictly positive $`\dot I`$ is observed at some finite ordinary time by the argument of (S4). This is another open test, including in parameters. Enumerate rectangles carrying these exclusion proofs or a valid chart (S10). Compactness gives a finite cover. Further subdivision can supply complex neighborhoods of closed smaller rectangles. The starting velocity disk and the use of strict tests remove any need to decide equality with its boundary.

For the regularity test, allow the placement to vary too. At the ordinary section the shape velocities $`W_{12}`$ are two independent velocity coordinates on the fixed-energy, zero-spin manifold since $`a\ne0`$ and $`v>0`$. The equations of the full graph are submersive there. The finite-time map between ordinary states has an analytic inverse by reversal. Thus the projection to placement is regular precisely when the two by two derivative of (S10) in $`(P,Q)`$ is invertible. Around an invertible root one can certify a strictly contracting inverse test on a closed rational rectangle with its image in the interior, as in (S8). Require an invertible rational preconditioner and contraction of the entire derivative enclosure. The test persists on a neighborhood, and its iteration computes the root. Search simultaneously for finitely many disjoint such rectangles and exclusion covers of the remaining compact set, allowing overlaps with the interiors of the rectangles. At regular inputs the search terminates by Theorem J. Conversely these tests certify regularity. This proves part 2.

## Elimination in one direction without a rank test

No interval of a straight line in the $`(P,Q)`$ plane can consist entirely of solutions. The fiber is compact and near each member is cut out by real analytic equations on an open neighborhood. If an interval belonged to it, at a finite endpoint of a maximal interval the analytic identity theorem would continue it. The same argument and compactness give finitely many solutions on every line, even if there is an arc in the full fiber. In particular there is no need to look for a generic projection.

Fix a real value of $`P`$. Around each solution at this value choose a small disk in complex $`Q`$ with rational real center and rational radius, disjoint from the other disks and contained in a chart. The holomorphic function

```math
                       f(P,Q)=F_1(P,Q)^2+F_2(P,Q)^2
```

is not identically zero on that line by the preceding paragraph. Choose the circles free of zeros. This property persists for a small complex neighborhood of the chosen $`P`$. On the real remainder of the vertical line obtain strict exclusion covers. Compactness supplies a strip of positive width with the same properties. Finite searches using interval enclosures, compact covers and rational cuts produce a partition into **closed vertical strips** with disjoint interiors. At each strip use its own finite disjoint disks, with the remaining real area covered by exclusions. Zero-free circles, chart domains and exclusion tests all have strict margins. A line with no solutions simply needs exclusions. This explains why this search terminates without locating a multiple real root or deciding any equality.

For each disk and all real $`P`$ in the strip use the contour integrals

```math
       s_j(P)=\frac{1}{2\pi i}\oint Q^j\,\frac{\partial_Q f}{f}\,dQ ,
                       \qquad j=0,1,\ldots .
```

The value $`m=s_0`$ is a constant nonnegative integer, obtained by approximation to error below $`1/4`$. The other moments are the power sums of the $`m`$ enclosed zeros with multiplicity. Newton's identities through $`j=m`$ give the coefficients of a monic polynomial $`L(P,Z)`$ of degree $`m`$, real for real $`P`$. They extend effectively to the strip's complex neighborhood. This is the contour construction behind the [Weierstrass preparation theorem](https://math.uchicago.edu/~may/REU2018/REUPapers/Li%2CXuan.pdf#page=3). All real roots of the polynomial are in the disk and satisfy (S10). All real solutions there occur among them. Shared strip boundaries are counted only once. This proves part 1. It is a finite description using analytic coefficients, with computable evaluation of those coefficients. It gives no elementary formula for them.

## Reading the answer in two batches

Ignore degree zero polynomials. For every other polynomial form the analytic functions

```math
 \Delta_j(P)=\det(s_{\alpha+\beta}(P))_{\alpha,\beta=0}^{j-1},
                    \qquad 1\le j\le m .                         \tag{S11}
```

At a parameter with exactly $`k`$ distinct complex roots the largest nonzero index is $`k`$. Indeed the moment matrix factors into a Vandermonde matrix, the positive integer multiplicities on a diagonal, and the transpose Vandermonde. At size $`k`$ the determinant is the product of the multiplicities times the **square**, without conjugation, of the Vandermonde determinant. At larger sizes the matrix is singular.

In the **first batch**, determine for each $`\Delta_j`$ whether it is identically zero on its real interval. Nonidentity is semidecidable by finding a nonzero value at a rational point. One all-zero-stream question decides each test. Choose the largest index $`k`$ with nonidentically zero determinant. The number of distinct complex roots is $`k`$ except possibly at the finitely many real zeros of $`\Delta_k`$. Use a complex rectangle containing the closed interval in its interior, lying in the extension domain, on whose boundary $`\Delta_k`$ has no zero. Rational search succeeds by isolation and compactness. The same contour calculation gives a monic polynomial with all the enclosed zeros.

The multiset of complex roots of a monic polynomial of known degree is computable, with multiplicities. For instance use rational disjoint disks of arbitrarily small radius with certified boundary winding counts summing to the degree, refining each cluster inside the preceding one. See [Pauly and Steinberg, Lemma 17](https://arxiv.org/pdf/1512.03024#page=12). Take the real parts of **all** these roots and clip to the strip endpoints. Add both endpoints and sort the resulting finite list with repetitions. This uses just continuous min and max. Extra cuts do no harm. All required cuts have now been specified without knowing which of the complex roots are real.

In the **second batch**, compare adjacent cuts for equality. At every cut and every midpoint of consecutive cuts, also including repetitions, compute the real parts of the complex roots of $`L`$ in sorted order. Test equality of adjacent values and test the polynomial at every one of the values for zero. At each cut also test the finitely many determinants (S11) for zero, to determine the number of distinct complex roots there. These are finite parallel questions, including any duplicate checks needed between adjacent strips at their common endpoint. The required evaluations are specified before any answer from this batch is used. This gives exactly the distinct real roots at all those samples.

Inside a nonempty open interval between cuts, all $`k`$ distinct complex roots stay separate. Each local branch is analytic even at constant multiplicity, by a small contour around it and division of its first moment by its multiplicity. Conjugation and separation imply that the number of real branches stays fixed. List them in strictly increasing order. Their values are computable there without further tests. Search for $`k`$ disjoint disks about distinct roots, using conjugate pairs of disks away from the real axis and symmetric disks with real centers for the remaining roots. The winding numbers and known value $`k`$ guarantee exactly one distinct root in each. Each branch has a limit at either endpoint by continuity of polynomial root multisets and separation of the distinct endpoint roots. To attach a branch effectively, enclose the endpoint roots in disjoint small disks isolating the known real ones from all others. Verify the same contour counts throughout a short one-sided interval. A sample there determines the target of each branch by strict containment. Refining these disks gives computable continuity up to the endpoints. At a strip boundary the classified point lists identify the same solutions. Thus the output can also give the incidence graph of the arcs and isolated points. The existence of any open-interval branch is equivalent to an infinite fiber. Otherwise only the cut lists remain.

When all roots are isolated with derivative rank at least one, use an alternative first step. At each root one component of (S10) can be solved by analytic implicit inversion for one variable in terms of the other. Cover by finitely many such small boxes and strict exclusions, as above. On each implicit graph the remaining equation is analytic and not identically zero by isolation. Strict contour certificates for this fact and for all its zeros are found by the same search. A single finite batch checks the real candidates for membership in the boxes, both equations and equality of repeated solutions. An ordinary fold has this property. This proves part 3.

## Why the count can jump

At a first turning height $`H_1`$ in Theorem K the count is two. Just above it the count is one. The height is computable by the transverse zero of the angular speed, as certified in that calculation. For a binary stream $`(b_j)_{j\ge1}`$ choose the height

```math
                   H_1+\varepsilon\sum_{j\ge1}2^{-j} b_j ,
```

with a fixed sufficiently small positive rational $`\varepsilon`$. The integer count distinguishes the all-zero stream. The same obstruction occurs at positive energy and fully unequal masses on a sufficiently small perturbation of a simple fold. The analytic inverse test for the fold equations is nonsingular by the transverse coordinate and nonzero second derivative in Theorem K, and the other preimages are regular. In particular one can take fixed computable parameters, and use scaling for a prescribed positive computable energy. This proves part 4. $`\square`$

The two-batch result is an upper bound. The jump gives a one-question lower bound. We have not shown that two batches are necessary. At negative energy the compact set over one starting placement can have a different structure, as the repeated delays in Theorem P indicate.
