# Calculating a direct collapse velocity

[Subject index](README.md#starting-velocities-and-first-lineups) · [Reader’s guide](../DirectCollapse.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

Take arbitrary positive masses and $`G>0`$. Prescribe any noncollinear triangle in space, with its labels and orientation fixed. Remove the uniform motion of the center of mass. Call a collapse **direct** if all three bodies remain noncollinear up to their common endpoint. Thus a direct arc has neither an intervening syzygy (a straight-line configuration) nor an intervening binary collision. It can have a radial turnaround.

**Theorem.** There is exactly one direct collapse velocity for each prescribed remaining time $`T>0`$. There is also exactly one for each prescribed energy $`E\ge0`$, and exactly one for each prescribed inward dilation $`D=-I'(0)/2\ge0`$. The three prescriptions are alternatives. The velocity depends continuously and computably on the data in each problem. Every non-equilateral example changes shape. For each fixed triangle an interval of negative energies admits at least two distinct direct velocities at each energy in the interval.

Uniqueness for the time problem holds among all direct Newtonian solutions, including stationary points of the action that one might not initially expect to minimize it. The proof uses a symmetric momentum matrix as a lower bound on the action of any competing path. The time and energy conclusions concern the initial value problem on the incoming side only.

## The two-edge matrix

Reverse time, placing the collision at $`t=0`$ and the prescribed configuration at $`t=T`$. Write $`X=(q_1-q_0,q_2-q_0)`$, a matrix with two spatial columns, and $`H=X^tX`$. Use superscript $`t`$ for transpose. With $`M=m_0+m_1+m_2`$, put

```math
 B=\frac{1}{M}
 \begin{pmatrix}m_1(m_0+m_2)&-m_1m_2\\-m_1m_2&m_2(m_0+m_1)\end{pmatrix},
 \quad C=B^{-1}.
```

Then $`I=\mathop{\mathrm{tr}}\nolimits(BH)`$ and $`2K=\mathop{\mathrm{tr}}\nolimits(\dot X B\dot X^t)`$. In edge order $`01,02,12`$, let $`\ell_i`$ be $`(1,0)^t,(0,1)^t,(1,-1)^t`$, respectively, and $`c_i`$ be $`G`$ times the corresponding product of masses. The positive potential is

```math
 V(H)=\sum_i c_i(\ell_i^tH\ell_i)^{-1/2},\qquad
 2\nabla V(H)=-\sum_i c_i(\ell_i^tH\ell_i)^{-3/2}\ell_i\ell_i^t .
```

The three squared lengths are independent linear coordinates on symmetric two by two matrices. Thus $`V`$ is strictly convex where these lengths are positive. Newton's equation is $`\ddot X B=2X\nabla V(H)`$.

A total collision has zero angular momentum. At full rank the condition says that $`\dot X B X^t`$ is symmetric. Its range lies in the plane of $`X`$, and multiplication by a right inverse of $`X^t`$ shows that $`\dot X B`$ also lies in that plane. Consequently there is a unique symmetric $`S`$ with

```math
 \dot X=X S C,\qquad \dot H=C S H+H S C,\qquad
 \dot S+S C S=2\nabla V(H).
 \tag{1}
```

Here the last identity follows from Newton's equation. The kinetic term on full-rank Gram paths is the supremum over symmetric $`P`$ of $`\mathop{\mathrm{tr}}\nolimits(P\dot H-H P C P)/2`$. This is a jointly convex function of $`H,\dot H`$. Its maximizer is $`S`$. The related positive matrix metric is discussed by [Bhatia, Jain and Lim](https://arxiv.org/abs/1712.01504).

## Existence and the singular boundary term

Minimize the action $`\int_0^T(K+V)\,dt`$ from zero to the prescribed $`X_T`$. The trial $`(t/T)^{2/3}X_T`$ has finite action. A bounded minimizing sequence has a weakly converging subsequence in $`H^1`$ and a uniformly converging subsequence. Lower semicontinuity of the kinetic integral and Fatou's lemma for the potential give a minimizer. The fixed-time [Marchal collision-avoidance theorem](https://arxiv.org/abs/math/0304449) in physical dimension two or three excludes interior collisions. The path is a smooth Newtonian solution there. An interior syzygy would let us rotate the entire portion between zero and that instant by a half-turn about the line of bodies in three dimensions, or reflect it in that line in the plane. The new minimizer must also be smooth. Therefore all three velocities at the join would be parallel to the line. Ordinary uniqueness would keep the bodies on the line up to the prescribed triangle, a contradiction. This proves direct existence.

Now take *any* direct solution. Its action is finite. Indeed $`I''=2K+2E`$ and $`I-Et^2`$ is convex, with value zero at $`0`$ and lower bound $`-Et^2`$. Its right derivative at zero is finite and nonnegative, so $`K`$ is integrable there. Use $`V=K-E`$. To control $`S`$, conjugate the Riccati equation in (1) by $`C^{1/2}`$. The resulting symmetric $`P=C^{1/2}SC^{1/2}`$ satisfies $`\dot P\preceq-P^2`$. Each unit-vector quadratic form $`p`$ therefore satisfies $`\dot p\le-p^2`$. Where $`p(t)>0`$ integrate the reciprocal from any earlier positive time to get $`p(t)\le1/t`$. Monotonicity gives

```math
                     P(T)\preceq P(t)\preceq t^{-1}\mathrm{Id}.
```

For every finite-action competitor $`Y`$ with $`Y(0)=0`$, Cauchy–Schwarz gives $`\|Y(t)\|_F^2\le t\int_0^t\|\dot Y\|_F^2\,du=o(t)`$. In particular the product of $`S(t)`$ with its Gram matrix tends to zero. No asymptotic expansion at collision is needed for this boundary argument.

## A supporting plane and the exact velocity

Write $`N=Y^tY`$, $`\langle A,B\rangle=\mathop{\mathrm{tr}}\nolimits(A^t B)`$ and $`\|Z\|_B^2=\mathop{\mathrm{tr}}\nolimits(Z B Z^t)`$. Complete the square using (1) and integrate by parts. For every such competitor, allowing a different terminal matrix, the exact identity is

```math
\begin{split}
 {\cal A}(Y)-{\cal A}(X)-\tfrac12\langle S(T),N(T)-H(T)\rangle
 =\int_0^T\! \big[&\tfrac12\|\dot Y-Y S C\|_B^2\\ &+V(N)-V(H)-\langle\nabla V(H),N-H\rangle\big]\,dt .
\end{split}
\tag{2}
```

One may first integrate from a positive lower endpoint and then pass to the limit. The right side is nonnegative. For the same terminal triangle equality forces the same Gram path by strict convexity. The first-order linear equation in the square, integrated backward from $`X_T`$, then forces $`Y=X`$ at every positive time. This proves the claimed uniqueness and identifies every direct solution as the unique minimizer. The same argument works for any number of bodies whose prescribed configuration is an affinely independent simplex in an ambient space of dimension at least the number of edges from one vertex, provided that number is at least two. In that case reflect in a proper subspace at the first proposed rank loss, use the corresponding mass matrix, and use the squared lengths of all edges as independent Gram coordinates.

Let $`W_T(H)`$ denote the minimum. It depends only on the terminal Gram matrix by orthogonal symmetry. Formula (2) gives a global supporting plane of slope $`S(T)/2`$. A smooth local choice of endpoint factor $`X_T`$ for nearby $`H`$ and a smooth variation supported near $`T`$ give the matching first-order upper bound by the endpoint first variation. Thus $`W_T`$ is differentiable and strictly convex on the positive cone. Its gradient is continuous there by convexity. The desired incoming velocities in edge form are $`-X_T S(T) C`$. For a constant shape the zero-spin solution is homothetic. At a full-rank central configuration $`\nabla V`$ is proportional to $`B`$, forcing equal lengths since $`B=\sum_i c_i\ell_i\ell_i^t/(GM)`$. This proves the shape assertion.

## Specifying energy or dilation

Fix $`H`$ and put $`z=T^{-4/3}`$, $`w(z)=W_1(zH)`$. Newtonian scaling gives $`W_T(H)=T^{1/3}w(z)`$. The forward ejection has endpoint dilation $`D=\mathop{\mathrm{tr}}\nolimits(S(T)H)`$. Integrating $`I''=2K+2E`$ gives $`W_T=2D-3ET`$, since $`I'(0+)=0`$ by finite kinetic action. Therefore

```math
 D(T)=2 z^{3/4}w'(z),\qquad
 E(T)=\frac{\sqrt z}{3}\,[4z w'(z)-w(z)] .
 \tag{3}
```

The positive strictly convex function $`w`$ is continuously differentiable. It is bounded near zero by the explicit trial $`([t(1-t)]^{2/3}+t\sqrt z)X_T`$ on $`[0,1]`$. It has a strictly positive lower bound there. Indeed a path that reaches mass radius one costs at least $`1/2`$ in kinetic action and one inside that radius costs at least $`\kappa`$ in potential action. Here $`\kappa=G(\sum_{i<j}m_i m_j)^{3/2}/\sqrt M`$. Convexity gives $`z w'(z)\to0`$ as $`z\downarrow0`$ by the secants at $`z/2`$ and $`2z`$.

For large $`z`$, $`w(z)\ge z\mathop{\mathrm{tr}}\nolimits(BH)/2`$ by kinetic action. Thus $`w'`$ is eventually bounded below by a positive constant. Wherever $`4zw'-w\ge0`$ we have $`w'>0`$. On that whole positive-derivative interval the bracket is strictly increasing by convexity, since

```math
 4z_2w'_2-4z_1w'_1-(w_2-w_1)
 \ \ge\ 3(z_2-z_1)w'_1
```

for $`z_2>z_1`$ and $`w'_i=w'(z_i)`$. It tends to infinity. Formula (3) now proves existence and uniqueness at every $`E\ge0`$. It also gives $`E(T)\to0`$ from below as $`T\to\infty`$. By continuity every energy strictly between the minimum and zero occurs at least twice. Two different times give distinct velocities by ordinary uniqueness up to the first endpoint.

For the dilation statement, suppose $`D(T)\ge0`$ along a sequence $`T\to\infty`$. The upper bound $`S(T)\preceq B/T`$ and $`\mathop{\mathrm{tr}}\nolimits(S(T)H)\ge0`$ force $`\|S(T)\|=O_H(1/T)`$ since $`H`$ is fixed and positive definite. The endpoint kinetic energy tends to zero, forcing $`E(T)\to -V(H)<0`$, a contradiction. Thus $`w'`$ is negative near zero. Strict convexity gives exactly one zero, and $`2z^{3/4}w'(z)`$ increases strictly from zero to infinity on the remaining ray. This proves the third assertion. For each nonnegative prescribed energy or dilation the scalar inverse can be bracketed by strict comparisons at rational times on either side. Computability of the fixed-time velocity is established by the polynomial certificates below.

## Why direct arcs cover the terminal part of every noncollinear collapse

Here is a short tail argument, including the possibility of earlier regularized binaries. It also supplies the endpoint estimates used to prove convergence of the certificates. Classical background includes [Moeckel's notes on triple collision, Section 7](https://www-users.cse.umn.edu/~rmoeckel/notes/Math8520Notes.Latest.pdf) and the [equations on the collision manifold](https://arxiv.org/abs/1705.00723).

Run toward collision and put $`r=\sqrt I`$, $`dt=r^{3/2}\,d\tau`$, $`Y=XB^{1/2}/r`$, $`v=\sqrt r\,\dot r`$, $`w=Y'`$, where a prime here denotes $`\tau`$ differentiation. The columns of $`Y`$ have total squared norm one. The virial tail bounds give $`-C_0\le v\le-c_0<0`$, and $`r'=vr`$. Thus $`\tau`$ runs to infinity and $`r`$ decays at least exponentially. Write $`\mathcal U(Y)=rV(H)`$. Away from a binary,

```math
 v'=\tfrac12\|w\|_F^2+Er,\qquad
 \tfrac12(v^2+\|w\|_F^2)=\mathcal U+Er.
```

The first relation integrates across each isolated binary by continuity of $`v`$ and the integrability of the singular kinetic energy. Thus $`\int^\infty\|w\|_F^2\,d\tau<\infty`$. A sufficiently close approach to the binary shapes implies $`\|w\|_F\ge1`$ by the second relation. An entire tail there is impossible, and infinitely many passages from the boundary of such a neighborhood to a strictly smaller one would each spend at least the positive intervening shape distance in this integral. Hence binary shapes are uniformly avoided on a late tail.

On this compact regular region the rescaled equations are smooth with bounded derivatives, so $`w\to0`$ and $`w'\to0`$. For example a bounded derivative and square integrability give the first limit, and a bounded second derivative gives the second by uniform continuity. With $`b_i=B^{-1/2}\ell_i`$, put

```math
 L(Y)=\sum_i c_i b_i b_i^t/\|Yb_i\|^3,\qquad
 Y''+\tfrac12 vY'=Y\big[(v^2/2-v')\mathrm{Id}-L(Y)\big].
```

Every accumulation shape satisfies $`YL=\mathcal U Y`$, hence is a central configuration. Up to rigid motions the choices are the equilateral shape and one Euler shape in each ordering. Strict angular convexity on an ordering arc gives the latter uniqueness as in the finite-horizon theorem. The accumulation set of the normalized Gram matrices is connected, and must consist of one such matrix.

For completeness, an Euler limit here forces motion on a line. A noncollinear state with zero angular momentum moves in a fixed plane, by (1) and uniqueness, also across regularized binaries. Use planar coordinates and let $`a=\det Y`$. Zero spin and unit norm imply $`wY^t`$ symmetric and traceless. Hence $`\det w=-a\|w\|_F^2`$, by multiplying by $`Y^{-t}`$ at full rank and using continuity. Differentiating twice gives

```math
 a''+\tfrac12 va'+(\mathop{\mathrm{tr}}\nolimits L-2\mathcal U+4\|w\|_F^2)a=0 .
```

At an Euler limit the occupied eigenvalue of $`L`$ is $`\mathcal U`$ and the other is strictly larger. Indeed in the trace-one Gram disk, the derivative of the potential from that boundary point toward the interior equilateral minimizer is strictly negative by convexity, and its gradient is $`-L/2`$. The limiting first-order matrix for $`(a,a')`$ consequently has both eigenvalues in the open right half-plane. For that matrix $`A`$ take $`P=\int_0^\infty e^{-A^t u}e^{-A u}\,du`$. Then $`A^tP+PA=\mathrm{Id}`$, so on a late tail the squared $`P`$-norm grows at least exponentially unless zero. Since $`a,a'`$ are bounded it must be zero. Collinearity on this tail persists on the entire incoming solution by uniqueness and analytic regularization, which contradicts a noncollinear state.

The remaining limit is equilateral, with $`v\to-\sqrt{2\kappa}`$. In ejection time $`t`$ from zero this gives $`r^{3/2}/t\to3\sqrt{2\kappa}/2`$ and $`t S(t)\to2B/3`$ by (1) and $`w\to0`$. In particular the Gram matrix divided by $`t^{4/3}`$ has a positive definite limit. A finite number of syzygies precede this direct tail on any finite incoming history from ordinary data. This follows from analyticity in regularized time on the compact prefix and the fact that the oriented area is not identically zero.

## A certificate from polynomial test functions

Here the independent variable is $`x=\log(T/t)`$, increasing toward collision. Use

```math
 H(t)=e^{-4x/3}F(x),\qquad S(t)=R(x)/t .
```

The letter $`F`$ denotes a symmetric Gram matrix in this subsection. The exact equations become

```math
 F'=\tfrac43F-C R F-F R C,\qquad
 R'=R C R-R+\sum_i T^2 c_i(\ell_i^tF\ell_i)^{-3/2}\ell_i\ell_i^t .
 \tag{4}
```

The boundary values are $`F(0)=H_T`$ and $`R(\infty)=2B/3`$. We can check a pair of continuous piecewise polynomial *test functions* $`F,R`$, constant after a finite cutoff. They need not solve (4). Require $`F`$ positive definite and define

```math
 D_F=F'-\tfrac43 F+C R F+F R C,\quad
 R+R'-R C R=\sum_i\beta_i\ell_i\ell_i^t,\quad
 d_i=\ell_i^t F\ell_i .
```

Require all $`\beta_i>0`$. For a general $`R`$, completion of the square gives a lower bound on $`T W_T(H)`$ affine in the endpoint $`H`$ with slope $`R(0)/2`$. In the remaining integral minimize, for each edge separately,

```math
        T^2 c_i d^{-1/2}+\tfrac12\beta_i d,\qquad d>0 .
```

The minimum is $`3(T^2 c_i)^{2/3}\beta_i^{1/3}/2`$. The common integration weight is $`e^{-x/3}`$. This proves a dual bound without needing the three independently minimizing lengths to make a triangle.

An upper bound comes from the trial Gram path $`F`$. It lifts horizontally to a spatial path with the desired endpoint. Indeed solve $`C Z F+F Z C=4F/3-F'`$ for symmetric $`Z`$, and use the corresponding linear equation $`\dot X=X(Z/t) C`$ backward. The Gram equation has the specified solution by uniqueness. The constant tail and bounded test matrices give finite action and $`X(0)=0`$ in physical time. With lower eigenvalue bounds $`l_F,l_C>0`$, the linear map $`P\mapsto C P F+F P C`$ on symmetric matrices has quadratic form at least $`2l_F l_C\|P\|_F^2`$. The kinetic square in the primal minus dual gap is therefore bounded by $`\|D_F\|_F^2/(8l_F l_C)`$ before applying the common weight.

For $`a=\beta_i d_i^{3/2}/(T^2 c_i)>0`$ the remaining dimensionless edge gap satisfies

```math
 1+\tfrac12 a-\tfrac32 a^{1/3}
   =\tfrac12(a^{1/3}-1)^2(a^{1/3}+2)
   \le (a-1)^2\le (a^2-1)^2 .
```

Consequently the total gap is bounded above by

```math
 \int_0^\infty e^{-x/3}
 \left[\frac{\|D_F\|_F^2}{8l_F l_C}
 +\sum_i\frac{T^2c_i}{\sqrt{d_i}}
  \left(\frac{\beta_i^2 d_i^3}{T^4 c_i^2}-1\right)^2\right]dx .
 \tag{5}
```

The high-accuracy residuals in this expression are polynomials with rational constants for rational data. Interval times can be handled by enclosing the two scalar occurrences of $`T`$.

To bound the endpoint velocity, keep the same $`R`$ and replace $`F`$ by $`F\pm\delta(1-x)_+D`$ where $`D`$ is symmetric with $`\|D\|_F\le1`$. Use the two coordinate diagonals and the symmetric matrix with off-diagonal entries $`1/2`$. If the perturbed gaps from the trial upper bounds to the affine dual lower bounds are at most $`P+Q\delta^2`$, the exact supporting plane (2) at the original endpoint yields

```math
       |(T S(T)-R(0))_{ij}|\le 2(P/\delta+Q\delta).
 \tag{6}
```

Indeed subtract the dual lower bound at the original endpoint from each trial upper bound at the perturbed endpoint. The only linear term remaining on the right is the dual slope. The two signs give the stated two-sided error.

The [rational checker](../../checks/src/collapse_action.py) takes $`l_F=\det(F)_{\rm low}/\mathop{\mathrm{tr}}\nolimits(F)_{\rm high}`$, and similarly for $`C`$. It uses $`\delta\le l_F/2`$ and $`\delta\le d_{i,\rm low}/4`$ on the first unit of $`x`$. Then $`D_F`$ changes in norm by at most $`\delta(7/3+2\|C R\|_F)`$ and $`d_i`$ by at most $`2\delta`$. If the unperturbed absolute polynomial residual in the edge term is bounded by $`b_i`$, its perturbed bound is $`b_i+10(1+b_i)\delta/d_{i,\rm low}`$ by expanding the cube. Using $`(a+b)^2\le2a^2+2b^2`$ gives the two nonnegative coefficients $`P,Q`$. Absolute coefficient sums on each local interval $`[-1,1]`$ bound suprema. At left endpoint $`x_0`$ the weight is bounded by $`2^{-\lfloor10x_0/21\rfloor}`$ since $`\exp(7/10)>2`$. The infinite tail uses three times that bound. All rounding in these inequalities is outward.

## Computability and the scope of a comparison

The limiting estimates above show that the exact $`F,R`$ converge to constants with positive limiting lengths and dual weights. Their derivatives tend to zero by (4). Truncate them far out and freeze at their last values. The error on the constant tail in (5) tends to zero. On each finite interval continuous piecewise linear interpolants with rational nodal values approximate the exact functions and their first derivatives piecewise to arbitrary accuracy, with the first Gram value imposed exactly. On sufficiently short cells the coefficient-sum bounds converge as well. For example the nonconstant coefficient of each linear polynomial is of order the cell width, and all products in the check have fixed degree. The support bound $`Q`$ remains bounded and the allowable cap on $`\delta`$ remains positive on the fixed initial unit. Thus enumerating rational tests and precisions eventually proves any requested accuracy by (6). For computable real input one can use the given endpoint itself for the first nodal value and refine all input intervals. All required strict inequalities persist. This is a termination proof by search. The fast [polynomial proposal](../../checks/src/collapse_trial.py) uses multiple shooting with mixed boundary conditions and can fail on a coarse mesh. The proposal is never trusted in (5) or (6).

For prescribed energy or dilation use strict scalar brackets from (3). The same test functions remain valid on a sufficiently small interval of durations, giving a converging enclosure of the entire bracket. For arbitrary supplied velocities a certified mismatch excludes that branch. Exact equality of unrelated real-number names still requires a separate argument. Equality cannot be inferred from interval overlap.

At a specified negative energy the set of possible direct times is contained in a computable compact subinterval of $`(0,\infty)`$. In fact endpoint speed gives $`|D|\le\sqrt{2I(E+V(H))}`$, and $`W_T=2D+3|E|T`$. Compare the kinetic lower bound $`I/(2T)`$ and the explicit upper bound $`W_T\le c T^{1/3}`$ for $`T\ge1`$ from the hump trial at $`z\le1`$. These exclude sufficiently small and large times respectively. An equivalent exact direct-velocity test minimizes the squared velocity discrepancy on this compact interval. This is a computable nonnegative real whose vanishing is the criterion. When direct collapse is promised, the minimizing time with zero discrepancy is unique by Newtonian uniqueness and can be enclosed by excluding the complement of small intervals. A history with earlier syzygies is covered by transporting a direct test from a later ordinary point. The tail theorem guarantees such a point for any noncollinear collapse. It supplies no uniform bound on how many earlier passages to examine.
