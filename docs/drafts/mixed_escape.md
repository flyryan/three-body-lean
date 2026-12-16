# When two limiting velocities coincide

[Subject index](README.md#starting-velocities-and-first-lineups) · [Reader’s guide](../Prediction.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

<details>
<summary>Definitions and results used below</summary>

* [G · Motion between two prescribed shapes and sizes](gram_arcs.md)
* [H · Positive energy without a lineup](escape_rays.md)

</details>

We give a certificate with an infinite analytic tail for the mixed case of Theorem H. Starting with an ordinary noncollinear triangle, prescribe the pair whose **limiting** velocities agree and the limiting speed of the third relative to their center. To select the launch, prescribe also the cosine of the angle between the slower separation of the pair and the outer displacement. The calculation treats configurations at infinity up to a common orthogonal change of frame. We keep the starting triangle fixed in physical space.

## Coordinates and an inequality valid on every finite prefix

Use Jacobi columns $`X=(q_1-q_0,q_2-(m_0q_0+m_1q_1)/p_m)`$ with $`p_m=m_0+m_1`$, $`a=m_1/p_m`$, $`b=m_0/p_m`$. Write $`\mu=m_0m_1/p_m`$, $`\nu=p_m m_2/(p_m+m_2)`$ and $`B=\mathop{\mathrm{diag}}\nolimits(\mu,\nu)`$, $`C=B^{-1}=\mathop{\mathrm{diag}}\nolimits(A,B_2)`$. Pair coefficients $`c_0,c_1,c_2`$ are $`G`$ times the mass products in order $`01,02,12`$. Write $`\beta^3=9G p_m/2`$, $`v>0`$ for the outer limiting speed, and $`\gamma`$ for the cosine. The rational implementation uses rational $`\beta,v,\gamma`$, $`|\gamma|<1`$, fixing the corresponding value of $`G`$.

Set the initial time to 1 and put

```math
 s=\log t,\quad z=t^{-1/3},\quad D=\mathop{\mathrm{diag}}\nolimits(t^{2/3},t),
 \quad F=D^{-1}X^tXD^{-1},\quad
 F_*=\begin{pmatrix}\beta^2&\beta v\gamma\\\beta v\gamma&v^2\end{pmatrix}.
```

Take a continuous positive definite trial $`F`$ with the prescribed initial Gram, equal to $`F_*`$ from a cutoff $`T`$ onward. Take a symmetric test momentum

```math
 S=t^{-1}B\mathop{\mathrm{diag}}\nolimits(2/3,1)+D^{-1} K D^{-1},
 \qquad K=\begin{pmatrix}p&q\\q&r\end{pmatrix}.
```

Here $`K`$ is a matrix, unrelated to the kinetic-energy notation elsewhere. Use primes for $`s`$ derivatives and set

```math
 \mathcal C=tD^{-1}CD^{-1}=\mathop{\mathrm{diag}}\nolimits(Az,B_2z^3),\qquad
 \mathcal L=tD(-\dot S-SCS)D
   =\mathop{\mathrm{diag}}\nolimits(2\mu/(9z),0)-K'-K\mathcal C K.
```

Decompose $`\mathcal L`$ uniquely as

```math
       \mathcal L=\sum_{i=0}^2 w_i\beta_i l_i l_i^t,\quad
       (w_0,w_1,w_2)=(1/z,1,1),\quad
       l_0=(1,0)^t,\quad l_1=(az,1)^t,\quad l_2=(-bz,1)^t .
```

The positive potential times $`t`$ is $`\sum_i w_i c_i/\sqrt{d_i}`$ with $`d_i=l_i^t F l_i`$. Require each $`\beta_i>0`$.

For every end time $`T'\ge T`$ make the actual terminal constraint $`X^tX=D F_*D`$ at that end. Completing the kinetic square for $`S`$ leaves the boundary contribution $`[\mathop{\mathrm{tr}}\nolimits(S X^tX)/2]_1^{T'}`$ and, apart from the square, the three functions $`w_i(c_i/\sqrt{d_i}+\beta_i d_i/2)`$ integrated in $`s`$. Minimize each scalar expression independently. This gives an affine lower bound on the minimum action with starting slope $`-S(1)/2`$. For a trial path lifting $`F`$ the cost above that bound is at most

```math
 \int_0^{\log T'}\left\{
 \tfrac12\mathop{\mathrm{tr}}\nolimits(J\mathcal C^{-1}J^t)
 +\sum_i\frac{w_i c_i}{\sqrt{d_i}}
                  \left(\frac{\beta_i^2 d_i^3}{c_i^2}-1\right)^2
                       \right\}\,ds,
 \qquad J=Z'-ZK\mathcal C,\quad Z=XD^{-1}.
 \tag{M1}
```

The scalar estimate is the same cube-root inequality used for the direct-collapse velocity. Both endpoints prescribe Gram matrices, so the lift may be chosen to control the kinetic square.

On the finite part write $`F=\left(\begin{smallmatrix}x&y\\y&w\end{smallmatrix}\right)`$ and $`E_F=F'-\mathcal C K F-F K\mathcal C`$. Let $`L`$ have diagonal entries $`(E_F)_{ii}/2`$, upper off-diagonal zero and lower off-diagonal $`(E_F)_{12}`$. Solve $`Z'=ZK\mathcal C+ZF^{-1}L`$ from a factor at launch. Differentiating shows $`Z^tZ=F`$. Since $`J^tJ=L^t F^{-1}L`$, the kinetic integrand is at most

```math
      \frac1{2\lambda_{\min}(F)}
        \left(\frac{(E_F)_{11}^2/4+(E_F)_{12}^2}{Az}
                     +\frac{(E_F)_{22}^2}{4B_2 z^3}\right).
```

This choice assigns the off-diagonal error to the column with the smaller growth exponent. On the tail use $`Z`$ constant, maintaining continuity at the join.

The true finite-time minimum has a supporting plane of starting slope $`-S_{\rm true}(1)/2`$ by Theorem G and the completed square with the true momentum, since both endpoint Grams are positive definite. Perturb $`F`$ at the starting end by $`\pm\epsilon(2z-1)_+ H`$ for a symmetric matrix of norm at most one. Use the two diagonal coordinate matrices and the off-diagonal matrix with entries $`1/2`$. If the upper bound in (M1) for all six trials is $`P+Q\epsilon^2`$, then

```math
                   |(S_{\rm true}(1)-S(1))_{ij}|
                             \le 2(P/\epsilon+Q\epsilon).
 \tag{M2}
```

Indeed the true value at the unperturbed start is at least the affine lower bound there. Apply its true supporting plane to each perturbation and subtract the affine bound at the perturbed start. The two signs give (M2). We prove this uniformly for every $`T'\ge T`$. By the construction and uniqueness of Theorem H the finite-time minimizers converge on initial intervals to the specified ray as $`T'\to\infty`$, with convergence of ordinary initial velocities. Thus (M2) encloses that **infinite-time** launch.

## Rational verification on the finite cells

Each cell uses a linear parameter from $`-1`$ to 1 with $`z`$ decreasing linearly from $`z_l`$ to $`z_r>0`$. The proposal (`mixed_trial.py`) approximates the equations $`E_F=0`$ and $`\beta_i=c_i/d_i^{3/2}`$, using $`(x-\beta^2)/z`$ in place of $`x`$ to avoid small differences. The checker (`mixed_escape.py`) accepts any polynomials satisfying its tests. Both $`F`$ and $`K`$ are checked for exact continuity. On a cell,
$`\partial_s=-(z/3)\partial_z`$ and the length in $`s`$ is at most $`3(z_l-z_r)/z_r`$. For $`\mathcal L_{12}=m,\mathcal L_{22}=n`$ compute

```math
          z\beta_1=m+bzn,\quad z\beta_2=azn-m,\qquad
          \beta_0=z\mathcal L_{11}-z^3(a^2\beta_1+b^2\beta_2).
```

These are polynomials. Bound suprema by sums of absolute coefficients, including in the numerators after clearing $`z`$ in (M1).

Use $`\lambda=\det(F)_{\rm low}/\mathop{\mathrm{tr}}\nolimits(F)_{\rm high}`$ and $`\epsilon\le\min(\lambda/2,\min_i d_{i,\rm low}/4)`$ on the support of the perturbation. Then both lower bounds may be halved. Each component of $`E_F`$ changes by at most $`\epsilon(2/3+2\|\mathcal C K\|_F)`$. The squared gaps change by at most $`2\epsilon`$, so if the unperturbed absolute scalar error in parentheses in (M1) is at most $`e_i`$, the perturbed one is bounded by $`e_i+10(1+e_i)\epsilon/d_{i,\rm low}`$. Applying $`(u+v)^2\le2u^2+2v^2`$ gives the checked $`P,Q`$.

## Infinite tail without a time mesh

Write $`z_0=T^{-1/3}`$, $`s_0=\log T`$, and $`p_0,q_0,r_0`$ for entries of $`K`$ at the join. Here $`q_0`$ is a scalar entry. For $`s\ge s_0`$ take

```math
      p=p_0,\qquad q=q_\infty(1+3Ap_0z),\qquad
      q_\infty=\frac{q_0}{1+3Ap_0 z_0},\qquad
      r=r_0-L_0(s-s_0),\qquad L_0=(c_1+c_2)/v^3 .
```

Require the denominator positive. The logarithmic term accounts for the leading outer force. The linear correction in $`z`$ cancels the term of order one in $`m/z`$. Explicitly

```math
       n=L_0-Azq^2-B_2z^3r^2,\qquad
       m/z=-3A^2 p_0^2 q_\infty z-B_2z^2 q r.
```

Use $`Q_0=\max(|q_0|,|q_\infty|)`$ and $`R_0=z_0(|r_0|+3L_0)`$ so that $`|q|\le Q_0`$, $`z|r|\le R_0`$. The two outer weights differ from $`c_i/v^3`$ by at most $`z D_o`$ and the inner from $`c_0/\beta^3`$ by at most $`z D_i`$, where

```math
 \begin{split}
 D_o&=A Q_0^2+B_2R_0^2+3A^2p_0^2|q_\infty|+B_2 Q_0 R_0,\\ D_i&=z_0\big(Ap_0^2+B_2 z_0^2 Q_0^2+z_0(L_0+2z_0D_o)\big).
 \end{split}
```

The outer squared gaps differ from $`v^2`$ by at most $`z(2\beta v+z_0\beta^2)`$. The inner one equals $`\beta^2`$. Check both the gap and weight lower bounds at $`z_0`$. To bound the absolute scalar error by $`z C_i`$, substitute the positive upper deviations at $`z_0`$ in $`\beta_i^2 d_i^3/c_i^2-1`$ and divide by $`z_0`$. This works term by term by the binomial expansion and the equality at $`z=0`$. Now $`\int_{s_0}^\infty z^j\,ds=3z_0^j/j`$. The contribution of the kinetic square is bounded above by

```math
 \tfrac12(\beta^2+v^2)\big[3A z_0(p_0^2+Q_0^2)
                         +B_2(Q_0^2z_0^3+3 z_0 R_0^2)\big]
```

using $`J=-ZK\mathcal C`$. These rational bounds complete the infinite comparison.

## Why finite tests can reach arbitrary precision

For these data with $`|\gamma|<1`$ the exact limiting pair of asymptotic directions spans the plane. On the true ray $`Z=XD^{-1}`$ is invertible and both it and its inverse are bounded on $`[1,\infty)`$. The inner column differs from its limit by $`O(z)`$ and its $`s`$ derivative is $`O(z)`$, by the radial and angular velocity estimates proving (H1). The outer column and derivative have corresponding errors $`O(z^3(1+s))`$, by integrating the acceleration of the outer displacement. For the exact momentum, $`K=Z^{-1} Z'\mathcal C^{-1}`$ is symmetric. Thus $`p,q`$ are bounded and $`r=O(1+s)`$. The tail bound tends to zero along these values at the join.

To see that the endpoint matching does not obstruct convergence, keep the exact $`K`$ on the finite part. Interpolate $`F`$ to $`F_*`$ over the last unit of $`s`$ using a linear cutoff. The changes to $`x,y`$ and their derivatives are $`O(z)`$, those to $`w,w'`$ are $`O(z^3(1+s))`$. In the Gram equation the last component uses the factor $`B_2 z^3`$, so the three defect entries have the same respective bounds. The kinetic estimate is $`O(z+z^3(1+s)^2)`$. The change of the inner squared gap is $`O(z)`$, and the changes to the outer ones are $`O(z)`$ or smaller. The weighted potential term in (M1) is therefore $`O(z)`$ on this last unit. The rest of the exact finite path incurs zero defect. The positive eigenvalue and gap margins are uniform on the support of the initial perturbation.

On each fixed truncated interval the functions of $`z`$ can be approximated piecewise in value and first derivative by continuous linear polynomials with rational nodes, preserving the prescribed endpoint data. The coefficient sum tests converge on subdivision, since the local nonconstant coefficients tend to zero and the products have bounded degrees. This also works for the $`z`$-cleared residuals since the cutoff is then fixed and positive. One can take dyadic cutoffs tending to zero. Hence search over finite tests and precisions eventually certifies any prescribed accuracy. This termination statement does not require convergence of the particular multiple-shooting proposal.

## Three exact launches from one scalene triangle

Use $`m=(3,4,5)`$, $`G=2/63`$, and initial positions $`(-4/7,0),(3/7,0),(1/3,1)`$, with zero center velocity. Prescribe $`\beta=v=1`$. All three preparations have energy $`35/24`$ and zero angular momentum. In each the first two velocities tend to the same vector, and the third separates from their center with limiting speed one. The three limiting velocity triples agree **up to an overall rotation**. Their orientations relative to the initial triangle are free. Here are rounded values of the first body's launch velocity and a later check of the cosine.

| Prescribed cosine | Initial horizontal | Initial vertical | Cosine at $`t=\exp(21)`$ |
|--:|--:|--:|--:|
| $`-1/3`$ | $`-0.509597442`$ | $`-0.387196359`$ | $`(-0.332831,-0.332819)`$ |
| $`0`$ | $`-0.536291325`$ | $`-0.426638936`$ | $`(0.000184,0.000187)`$ |
| $`1/3`$ | $`-0.556977401`$ | $`-0.467424851`$ | $`(0.333175,0.333179)`$ |

The audit (`verify_mixed_escape.py`) uses 336 polynomial cells of degree 28, with the analytic tail beginning at $`z=2^{-112}`$. Each launch component is enclosed to width below $`1.2\,10^{-15}`$. A coarser certificate uses 114 cells of degree 23 and $`z=2^{-57}`$. Each of its intervals contains its finer counterpart. Broken matching and missing tails are rejected.

The last column comes from a separate initial-value check. It integrates rescaled **physical vectors**, without using the Gram or momentum equations. Put $`L=X_1/t^{2/3}`$ for the inner vector and $`N=X_2/t`$ for the outer vector. Define $`f(u)=u/|u|^3`$. Newton's equations give

```math
 \begin{split}
 L''+\tfrac13 L'-\tfrac29 L
      &=-G p_m f(L)+Gm_2 z^2[f(N-bzL)-f(N+azL)],\\ N''+N'&=-G(p_m+m_2)z^3[b f(N+azL)+a f(N-bzL)] .
 \end{split}
```

Use $`z'=-z/3`$ and $`(1/|u|)'=-\langle u,u'\rangle/|u|^3`$ to make the equations polynomial. Enclose them from the initial velocity boxes with 84 steps in $`s`$, checking positive area and inverse lengths throughout. At $`s=21`$ both rescaled lengths are within $`2\,10^{-5}`$ of one in every run. The finite-time checks corroborate the launches. The exact limiting values follow from (M1)–(M2) and the ray theorem.
