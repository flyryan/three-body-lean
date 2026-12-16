# A common set of equations for all three pairs

[Subject index](README.md#the-seven-pass-experiment-and-its-methods) · [Reader’s guide](../Seven.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

Given three distinct initial positions, arbitrary finite velocities, positive masses and $`G>0`$, a single polynomial system gives the maximal binary-regularized solution in both directions. It uses the same equations through every change of closest pair. The initial total angular momentum may vanish. A finite triple endpoint is approached at infinite parameter. One power series, with an input-independent convergence estimate, represents the whole orbit in these coordinates. A separate continuation algorithm keeps the work polynomial in the length of the transformed interval and the requested bits.

This is a representation in a new time variable. The endpoint of the physical clock can remain unknown. The result supplies no preferred Newtonian motion after total collision. [Sundman's series](https://doi.org/10.1007/BF02422379), [Heggie's simultaneous regularization](https://doi.org/10.1007/BF01227621), [symmetric reduction and blow-up in the plane](https://arxiv.org/abs/1202.0972) and [uniform time renormalization and majorants](https://arxiv.org/abs/2103.12839) are important precedents. The features used together here are a weighted momentum constraint, two normalizations, and a compact polynomial encoding of the scale and physical clock. We give the derivation and constants to allow direct comparison. We make no claim of priority.

## An all-pairs Hamiltonian

Take cyclic oriented edges $`01,12,20`$. Their incidence matrix $`B`$ has entries $`-1,+1`$ at the start and end of each edge. In the center-of-mass frame let $`x=Bq`$, $`r_i=|x_i|`$, $`R=\sum r_i`$, $`a=\sqrt R`$. Let $`c_i`$ be $`G`$ times the product of the masses at an edge and put

```math
 A=B\mathop{\mathrm{diag}}\nolimits(1/m_b)B^t,\quad \alpha_i=A_{ii},\quad
 H=\tfrac12\sum_{i,j} A_{ij}P_i\cdot P_j-\sum_i c_i/r_i.
```

Choose $`B^tP`$ equal to the centered body momenta. The common shift freedom of the three $`P_i`$ fixes a unique representative by $`\sum_i r_iP_i=0`$. The one-form $`\sum P_i\cdot dx_i`$ equals the physical momentum one-form on the centered subspace, and $`\sum x_i=0`$.

Use the Hopf map $`Q`$ and $`L=DQ/2`$ of the spatial binary construction on *every* edge. In particular

```math
 Q(b,c,d,e)=(2(bd+ce),\,2(cd-be),\,b^2+c^2-d^2-e^2).
```

We have $`Q(u)=L(u)u`$, $`L(u)v=L(v)u`$ and $`L(u)L(u)^t=|u|^2\mathrm{Id}`$. Lift

```math
 x_i=Q(u_i),\quad w_i=2L(u_i)^t P_i,\quad
 b_i=\tfrac12 L(u_i)w_i=r_iP_i .
```

The energy $`E`$ is fixed by the initial data. In the following sums $`j,k`$ are the two remaining edges when $`i`$ is singled out, and $`k`$ is the remaining edge for a pair $`i,j`$. The polynomial Hamiltonian with $`dt/d\sigma=\prod r_i`$ is

```math
 K=\sum_i r_j r_k(\alpha_i|w_i|^2/8-c_i)
 +\sum_{i < j} A_{ij} r_k b_i\cdot b_j-E\prod_i r_i,\qquad r_i=|u_i|^2 .
 \tag{1}
```

Indeed $`K=(H-E)\prod r_i`$ on the zero fiber-momentum level. Each complex phase rotation of a Hopf fiber is a symmetry of (1). Off collision take local coordinates consisting of $`x_i`$ and its fiber angle. The equality of momentum one-forms gives reduced momentum $`P_i`$ and angle momentum zero. Hamilton's equations in these coordinates on this level are those of $`(H-E)\prod r_i`$ in the edge variables. On $`H=E`$ the edge velocity is $`(\prod r_i)AP`$ and its sum vanishes. The projected momentum equation is the Newtonian force times the same time factor. This proves equivalence independently of the choice of section.

To maintain the weighted constraint, compute $`\delta=R^{-1}\sum_i db_i/d\sigma`$ from the uncorrected Hamiltonian field, then add $`-2L(u_i)^t\delta`$ to each $`dw_i/d\sigma`$. Its change in $`db_i/d\sigma`$ is $`-r_i\delta`$. This is a common momentum shift, annihilated by $`B^t`$ and $`A`$. It preserves the zero fiber momenta. The corrected field is analytic everywhere with $`R>0`$, and the physical constraints extend there by continuity and analytic continuation.

## Normalization with universal coefficients

Write $`c_*=\max c_i`$, $`\alpha_*=\max\alpha_i`$ and

```math
 d_i=\sqrt{\alpha_i/\alpha_*},\quad g_{ij}=A_{ij}/\sqrt{\alpha_i\alpha_j},
 \quad k_i=c_i/c_*,\quad C=\sqrt{8/(\alpha_*c_*)}.
```

All $`d_i,g_{ij},k_i`$ have absolute value at most one. Use new time $`s`$ and variables

```math
\begin{gathered}
 u_i=a U_i,\quad w_i=\sqrt{8c_*/\alpha_i}\,W_i,\qquad
 h=(1+\sum|W_i|^2+|E|a^2/c_*)^{-1/2},\\ V_i=h W_i,\quad e=Ea^2h^2/c_*,\quad f=|E|a^2h^2/c_*,
 \qquad d\sigma/ds=C h/a^3 .
\end{gathered}
```

No test for $`E=0`$ is required. Set $`\rho_i=|U_i|^2`$, $`Z_i=L(U_i)V_i`$, $`\Pi=\rho_0\rho_1\rho_2`$. Factoring $`c_* a^4/h^2`$ from (1) gives

```math
 F=\sum_i \rho_j\rho_k(|V_i|^2-k_i h^2)
      +2\sum_{i < j}g_{ij}\rho_k Z_i\cdot Z_j-e\Pi .
```

Take the partial derivatives $`X_i=F_{V_i}`$, $`Y_i=-F_{U_i}`$ with $`h,e`$ held fixed. Define

```math
\begin{split}
 \Delta&=\sum_i[L(X_i)V_i+L(U_i)Y_i],\\ P_i^*&=d_i X_i,\qquad D_i=d_i[Y_i-L(U_i)^t\Delta],\\ \gamma&=\sum_i U_i\cdot P_i^*,\qquad
 \chi=\sum_i V_i\cdot D_i+f\gamma .
\end{split}
```

Direct substitution in (1), differentiating with the current scale factors frozen before applying the chain rule, gives

```math
\begin{split}
 U_i'&=P_i^*-\gamma U_i,\qquad V_i'=D_i-\chi V_i,\\ h'&=-\chi h,\quad e'=2(\gamma-\chi)e,\quad f'=2(\gamma-\chi)f,\\ a'&=\gamma a,\qquad t'=C a^3 h\Pi .
\end{split}
\tag{2}
```

For example the raw derivative of $`\sum Z_i/d_i`$ before the common shift and rescaling is $`\Delta`$. The correction subtracts $`\sum L(U_i)L(U_i)^t\Delta=\Delta`$. Also $`a'/a=\gamma`$ follows from $`\sum\rho_i=1`$, and $`-h'/h=\chi`$ from differentiating $`h^{-2}`$. These identities check both scale factors separately.

The core has 27 coordinates and satisfies

```math
 \sum\rho_i=1,\quad h^2+\sum|V_i|^2+f=1,\quad f=|e|,\quad
 F=0,\quad\sum Q(U_i)=0,\quad \sum Z_i/d_i=0 .
```

These are analytic identities, using $`f=\pm e`$ with the fixed sign of the initial energy. They hold first on an ordinary interval and therefore on the whole real interval of existence. All core coordinates are bounded by one. Thus the core exists for every real $`s`$, $`a,h`$ are strictly positive at finite $`s`$, and $`t`$ stays finite on each compact parameter interval. The three centered positions are recovered linearly from $`x_i=a^2 Q(U_i)`$. Add the affine center of mass at physical time $`t`$.

## Projection at each binary and maximality

If $`\rho_i=0`$, closure gives $`\rho_j=\rho_k=1/2`$ and $`F=0`$ gives $`|V_i|^2=k_i h^2`$. In particular $`U_i'=2d_i\rho_j\rho_k V_i\ne0`$. Thus $`r_i`$ has an isolated quadratic zero and $`t-t_b`$ a cubic zero at the encounter. There are finitely many such points on compact $`s`$ intervals, and the clock is strictly increasing.

For agreement with the single-pair continuation, use the local parameter $`d\lambda=dt/r_i`$. Then $`d\lambda/ds=C a h\rho_j\rho_k`$ is analytic and positive at the collision. The projected positions are analytic in $`\lambda`$ and agree with the single-pair solution on the incoming overlap. The single-pair KS continuation is analytic in $`\lambda`$ too. The identity theorem gives the same outgoing positions. Physical velocities at the collision are not part of this assertion.

Conversely, $`s`$ cannot diverge at a regular physical point. For example the gauge gives the exact identity

```math
 \frac1{R h^2}=\frac1R+\frac{|E|}{c_*}
       +\frac1{2c_*}\sum_i\alpha_i\rho_i|P_i|^2 .
 \tag{3}
```

On a compact ordinary interval all right-hand terms are bounded. In a single-pair binary neighborhood only the two colliding body momenta can diverge, and their magnitudes are $`O(r_i^{-1/2})`$. The third momentum stays bounded. The weighted variance identity

```math
       \sum_i \rho_i|P_i|^2
       =\sum_{i < j}\rho_i\rho_j|P_i-P_j|^2
```

keeps (3) bounded there, since each large momentum occurs with the small weight $`\rho_i`$. The local derivative $`ds/d\lambda`$ is bounded. Together with the physical endpoint theorem this proves that the image of the real $`s`$ axis is exactly the maximal incoming and past binary-regularized physical interval. Either end is infinite or a total collision. At a finite end every centered position tends to zero.

## One series with a universal strip

For a bounded representation of the two quadratures set

```math
 A_0=a/a(0),\qquad \theta=t/(C a(0)^3),\qquad
 p=(1+A_0^6+\theta^2)^{-1/6},\quad b=A_0p,\quad z=\theta p^3 .
```

Replace the last line of (2) by the three polynomial equations

```math
 k=b^3h\Pi,\quad \lambda=\gamma b^6+zk/3,\qquad
 p'=-\lambda p,\quad b'=(\gamma-\lambda)b,\quad z'=k-3\lambda z .
 \tag{4}
```

Initially $`p=b=2^{-1/6}`$ and $`z=0`$. We have $`p^6+b^6+z^2=1`$, with $`p>0`$ at finite real parameters. The full field $`\Phi`$ of the 30 bounded variables has degree at most 15, even counting the nine dimensionless coefficients as constant unknowns.

We give explicit majorants. Use the maximum of the Euclidean norm of the twelve $`U`$ entries together, that of the twelve $`V`$ entries together, and the magnitudes of the individual remaining scalars, including parameters. For absolute product estimates replace all inputs and graph operations by their absolute majorants. If these norms are at most $`q\ge1`$, $`\sum\rho_i\le q^2`$ and $`\sum|Z_i|\le\sqrt3 q^2`$ by the Frobenius bound for the entrywise absolute matrix $`L`$. Put

```math
\begin{split}
 K_i&=|V_i|^2-k_i h^2,\qquad
 B_i=2(g_{ij}\rho_k Z_j+g_{ik}\rho_j Z_k),\\ A_i&=\rho_j K_k+\rho_k K_j+2g_{jk} Z_j\cdot Z_k-e\rho_j\rho_k,\\ X_i&=2\rho_j\rho_k V_i+L(U_i)^tB_i,\qquad
 Y_i=-2A_iU_i-L(V_i)^tB_i .
\end{split}
```

Bounds for $`K_i,B_i,A_i`$ are $`2q^3,2\sqrt3 q^5,9q^5`$, respectively. Hence $`\|X\|\le8q^6`$, $`\|Y\|\le24q^6`$, $`|\Delta|\le32\sqrt3 q^7`$, $`\|D\|\le120q^9`$, $`|\gamma|\le8q^8`$ and $`|\chi|\le128q^{10}`$. All field blocks are bounded by $`272q^{15}`$. Each product estimate holds coefficientwise for series of nonnegative majorants with constant term at least one, by convolution and the same norm inequalities. Lower powers are majorized coefficientwise by higher powers.

The scalar solution of $`q'=272q^{15}`$, $`q(0)=1`$, is $`(1-3808s)^{-1/14}`$. At any real center this majorizes the series of (2), (4). Disks of radius $`\omega=1/8192`$ glue uniquely on overlaps along the real line. On $`|\mathop{\mathrm{Im}}\nolimits s|<\omega`$ every component has magnitude less than two. With

```math
 u=\tanh\!\left(\frac{\pi s}{4\omega}\right),\qquad
 (1-u^2)\frac{dY}{du}=\frac{4\omega}{\pi}\Phi(Y),
```

all 30 variables therefore have a single power series on $`|u|<1`$. Every coefficient has magnitude at most two by Cauchy's estimate, so the degree-$`n`$ tail is bounded by $`2|u|^{n+1}/(1-|u|)`$. To form the next coefficient apply the polynomial products to those already known, multiply by the geometric series for $`(1-u^2)^{-1}`$, then divide by the new degree. Read out $`a=a(0)b/p`$ and $`t=C a(0)^3 z/p^3`$. The ratio denominators are positive on the whole real open interval. This gives an exact parametric representation even when a zero-spin solution has a finite endpoint. Its disk parameter approaches one extremely rapidly. Recentered continuation is the practical evaluation method.

[Polynomial field and Cartesian maps](../../checks/src/global_flow.py)
