# Near misses and the pair left behind

[Subject index](README.md#exact-lineups-and-close-approaches) · [Reader’s guide](../Prediction.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

<details>
<summary>Definitions and results used below</summary>

* [F · First lineups for unequal masses](shape_rays.md)
* [J · Counting launches at nonnegative energy](all_collapses.md)
* [L · Bounding earlier lineups](lineup_bound.md)
* [O · Evaluating at a possible final instant](endpoint_evaluation.md)
* [S1–S4 · Excluding an earlier lineup](shape_barrier.md)
* [S · Isolating possible launches](launch_atlas.md)
* [Y · Size histories that end in total collision](collapse_inertia.md)
* [AA · Predicting positions through close encounters](fast_forecast.md)

</details>

Suppose the initial triangle, masses, center velocity and centered energy are fixed. Sample the remaining velocities from a smooth distribution. Two natural questions are how small the system ever becomes, and how much binding energy an escaping third body can leave in the other pair. They can be answered together near a regular launch leading to total collision.

The underlying scaling idea is important prior work. [Heggie and Sweatman, *Three-body scattering near triple collision or expansion*](https://doi.org/10.1093/mnras/250.3.555) use the characteristic exponents of central configurations to predict scattering statistics. In particular see their [order estimate (48) and discussion of independently distributed perturbation coefficients](https://academic.oup.com/mnras/article-pdf/250/3/555/3189779/mnras250-0555.pdf#page=11). Here we start with a density on an ordinary velocity sphere and treat nonlinear motion all the way to the future outcome. We give a limit with a coefficient, including a conditional law that cancels the density at the starting point. The conditioning and the restriction to a noncollinear starting triangle matter. The result is not about all incoming scattering experiments.

## A joint tail law

Fix positive masses, $`G>0`$, a noncollinear placement and $`E\ge0`$. Write $`r=\sqrt I`$, $`V=rU`$, $`M_{\rm tot}=\sum m_i`$, $`W=\sum_{i<j}m_i m_j`$ and $`\kappa=G\sqrt{W^3/M_{\rm tot}}`$. Use any of these sampling spheres for centered velocities at the specified energy.

| Velocity space | Dimension of sphere | Number $`j`$ of free spin components |
|---|---:|---:|
| Three spatial dimensions | 5 | 3 |
| Plane of the triangle | 3 | 1 |
| Angular momentum constrained to zero | 2 | 0 |

A collapse velocity is **regular** if the two matching equations on the last direct portion have nonsingular two by two velocity differential on the zero-spin sphere, as in Theorem S. This always holds for the unique direct launch. It holds for every launch at a regular placement of Theorem J, even when there are earlier alignments or binaries.

Put

```math
 \begin{split}
 \lambda_{1,2}&=\frac{3\kappa}{2}
       \left(1\mp\sqrt{1-3 W/M_{\rm tot}^2}\right),\\ \gamma_i&=\frac{1+\sqrt{1+8\lambda_i/\kappa}}4,\qquad
 \Lambda=\gamma_1+\gamma_2+j/2 .
 \end{split} \tag{AD1}
```

Let $`M`$ be the infimum of $`r`$ over the future. Write $`B_i`$ for the final binding energy of pair $`i`$ if that pair stays bounded and its exterior body escapes with positive asymptotic speed and strictly negative limiting inner energy. It is the negative of that inner limit. Otherwise put $`B_i=0`$. Write $`B=\sum B_i`$. At total collision set $`M=B_i=0`$. This convention on the null set of exact collapses will not affect probabilities.

**Theorem AD.** Take a continuous probability density on the chosen sphere with respect to smooth area, positive at a regular collapse velocity and supported in a sufficiently small neighborhood of that launch. As $`\epsilon\downarrow0`$,

```math
 \begin{split}
    \Pr(M\le\epsilon)&= C\epsilon^\Lambda+o(\epsilon^\Lambda),\\ \Pr(B_i\ge1/\epsilon)&= C_i\epsilon^\Lambda+o(\epsilon^\Lambda),
            \qquad 0 < C<\infty,\qquad 0\le C_i<\infty .
 \end{split} \tag{AD2}
```

For $`j=1,3`$, $`\sum C_i>0`$ for **all positive masses**. For $`j=0`$ we prove this positivity for equal masses and a neighborhood of them. We do not infer it for every zero-spin mass ratio. The statement also holds on the entire velocity sphere at a regular placement, with density positive at at least one collapse velocity.

The conditional distribution of $`(M B_1,M B_2,M B_3)`$ given $`M\le\epsilon`$ tends to a compactly supported probability law depending only on the masses, $`G`$ and the choice of sphere. In particular the ratios $`C_i/C`$ are independent of the density, the starting triangle, energy and regular launch. Jointly with this vector, $`M/\epsilon`$ tends to an **independent** variable with distribution function $`x^\Lambda`$ for $`0\le x\le1`$. No assumption of independent velocity components is needed. With equal masses the exponent is $`(1+\sqrt{13}+j)/2`$, about $`3.8028`$ for free spatial velocities. These are tail exponents, not density exponents.

### An escape estimate

We first justify the continuity properties used for this probability calculation. On any complete future at nonnegative energy, $`D=\dot I/2`$ tends to $`+\infty`$ and $`r`$ tends to infinity. Indeed $`\dot D=2E+U\ge\kappa/r`$. A finite upper bound on $`D`$ would give $`r=O(\sqrt{1+t})`$ and contradict the integrated inequality. The minimum radius on a noncollapsing input is positive and continuous there, by choosing any finite ordinary time with $`D>0`$ and using continuity of the regularized compact prefix. Similarly a compact family of noncollapsing inputs has a common positive lower bound.

For a pair use $`x,y,\mu,\nu,h`$ as in (AA6), now writing $`r`$ for the mass radius and $`l=|x|`$. Fix $`\delta>0`$, with $`E`$ and the conserved spin bounded. If $`h\le-\delta`$ at sufficiently large $`r`$ and sufficiently large positive $`D`$, then $`l\le Gm_i m_j/\delta`$ for that pair. Its contributions to $`D`$ and spin have norms at most $`\sqrt{2\mu Gm_i m_j l}`$. Thus $`y\cdot\dot y>0`$, $`|\dot y_\perp|\lesssim_\delta 1/r`$ and $`V_0=|\dot y|\ge\sqrt{2\delta/\nu}`$. Here $`\dot y_\perp`$ is the component perpendicular to $`y`$. The exterior radial speed is at least $`3V_0/4`$ after increasing the thresholds.

While $`h<-\delta/2`$ and the radial speed is at least $`V_0/2`$, the inner pair stays bounded, $`|\ddot y|\le C/|y|^2`$ and the remaining total variation of $`\dot y`$ on that interval is at most $`C'/(|y(0)| V_0)`$, measuring time from the test. The lower bound for the radial speed improves strictly by integrating $`(|y|)''\ge-|\ddot y|`$. Moreover $`h=E+U_{\rm out}-\nu|\dot y|^2/2`$ changes by at most $`C''/|y(0)|`$ since $`U_{\rm out}=O(1/|y|)`$. Take the threshold so this is less than $`\delta/4`$. This proves permanent escape and a negative limit of $`h`$. The proof is uniform even for large $`V_0`$ and through every subsequent internal binary.

It follows that **each $`B_i`$ is continuous at every noncollapsing input**, including when it vanishes. For a positive value, apply the estimate arbitrarily late with a fixed smaller $`\delta`$, making the remaining error arbitrarily small. The same tests apply to nearby inputs and no other pair can then stay bounded. If all $`B_i=0`$, fix $`\delta>0`$ and take a late ordinary time with both escape thresholds passed. No pair has $`h\le-\delta`$ there. Require these strict tests also for nearby solutions. At later times neither $`D`$ nor $`r`$ decreases. A crossing down through $`-\delta`$ would keep that pair above $`-2\delta`$ thereafter by the same estimate. A crossing cannot be skipped at an intervening binary. Indeed where $`h\le-\delta/2`$ is possible the pair is bounded, the third body is far away and the exterior formula makes $`h`$ continuous. On entering this bounded-distance region the kinetic energy is nonnegative. Thus all neighboring binding energies are at most $`2\delta`$. This proves the continuity assertion. The proof works as $`E`$ decreases to zero from above.

## The local dynamics and the measure entering them

Work on the incoming leg, take an ordinary section at a small fixed radius $`r_0`$ near collision and set

```math
              s=\log(r_0/r),\qquad k=Er=k_0 e^{-s}.
```

Write a centered mass-orthonormal configuration as $`X=rY`$, $`\|Y\|=1`$. In the time $`dt=r^{3/2}d\tau`$ let $`v=d\log r/d\tau<0`$, $`w=dY/d\tau`$. The equations are

```math
  v^2+|w|^2=2(V+k),\quad v_\tau=k+|w|^2/2,\quad
  w_\tau=\nabla_{\!S}V-vw/2-|w|^2Y,                            \tag{AD3}
```

where the gradient is on the unit mass sphere. These follow by differentiating $`X=rY`$ in Newton's equation. They allow nonzero angular momentum. For $`P=Y_s=-w/v`$ the radial square is $`v^2=2(V+k)/(1+|P|^2)`$. All equations in $`s`$ are analytic near the motion of constant equilateral shape.

Divide out rotations of the placement but **retain** rotational velocity. This is an ordinary smooth quotient at full rank. For example choose a rotating orthonormal frame by the first Jacobi vector and the part of the second perpendicular to it. There are two local shape coordinates $`z`$ centered at the equilateral shape. The tangent vector $`P`$ has two horizontal components and $`j`$ vertical ones from infinitesimal rotations. They can be expressed in an analytic orthonormal frame, horizontal vectors being orthogonal to the rotation orbit in the mass metric. With zero spin set the vertical components to zero. Use local coordinates with horizontal derivative the identity at the pole, and diagonalize the shape Hessian there. The linearization on horizontal modes is

```math
       z_{i,s}=P_i,\qquad P_{i,s}=\lambda_i z_i/(2\kappa)+P_i/2.
```

On the vertical components it is just $`P_s=P/2`$. In fact the rotating-frame terms are quadratic in the tangent variables, and the potential is rotation invariant. The horizontal eigenvalues of the Hessian are precisely the $`\lambda_i`$ in (AD1). From (Y2) the Hessian in the mass metric is $`3\kappa`$ times the weighted second moment of the $`\ell_i`$. Its normalized trace is one. The determinant of the planar covariance of three unit vertices $`120^\circ`$ apart is $`27w_1 w_2 w_3/4`$ by the squared area formula, for weights $`w_i=m_jm_k/W`$. Divide by $`(1-|\sum w_i t_i|^2)^2=(3\sum_{i<j}w_iw_j)^2`$ to obtain $`3W/(4M_{\rm tot}^2)`$. This gives (AD1).

The incoming direct graph from the local hyperbolic construction (S9) gives $`P=\Omega(z,k)`$ with zero vertical components, analytic, $`\Omega(0,k)=0`$. Its horizontal linearization at $`k=0`$ is $`-\mathop{\mathrm{diag}}\nolimits(\beta_i)`$, where $`\beta_i=\gamma_i-1/2>0`$. The graph is invariant also in the unrestricted equations, by zero spin. Let

```math
              h=P-\Omega(z,k).
```

Here $`h`$ denotes a vector measuring the velocity mismatch, no longer the energy of a pair. Its equation has derivative $`L=\mathop{\mathrm{diag}}\nolimits(\gamma_1,\gamma_2,1/2,\ldots,1/2)`$ in $`h`$ at zero. There are $`j`$ last entries. Make a fixed linear change $`x=z-Kh`$ removing the linear $`h`$ term in $`z_s`$. Such a $`K`$ exists since all $`\beta_i+\gamma_l`$ and $`\beta_i+1/2`$ are positive. We have

```math
 \begin{split}
 x_s&=f(x,h,k)=-A x+f_2(x,h,k),\qquad A=\mathop{\mathrm{diag}}\nolimits(\beta_1,\beta_2),\\ h_s&=g(x,h,k)=L h+g_2(x,h,k),\qquad k_s=-k,                   \\ f_2&=O((|x|+|h|+k)^2),\quad
 g_2=O((|x|+|h|+k)|h|),\qquad \mathop{\mathrm{tr}}\nolimits L=\Lambda .
 \end{split} \tag{AD4}
```

In particular $`g_x=O(|h|)`$, a consequence of the exact invariant graph.

At the ordinary section, $`h(0)`$ supplies local coordinates on the starting velocity sphere near the specified launch. For zero spin this is regularity. The measurement at a fixed late physical time may be moved to a fixed radius by transversality. Indeed the differential of the matching equations annihilates the flow on their zero set, and moving between local sections multiplies their transverse differential by an invertible matrix. Any earlier binaries are crossed analytically between ordinary sections as in Theorem J. For the other spheres the $`j`$ vertical components have surjective derivative by conservation of angular momentum. More explicitly, at the initial rank-two placement the rotational tangent space has dimension $`j`$ and is orthogonal to the actual velocity by zero spin. Its variations are available in the kinetic sphere and the inertia matrix on rotations is positive definite. At the matching section spin is an invertible linear combination of vertical velocity coordinates times the nonzero radial and scale factors. Frame and scale derivatives multiply zero spin at the reference. The kernel reduces to the stated zero-spin differential. Thus initial data at the section form a graph $`x(0)=\chi(h(0))`$ with a continuous positive density $`p(h(0))`$ in these coordinates.

We may take $`\chi(0)`$, $`k_0`$ and $`\|\chi'\|`$ arbitrarily small by advancing along the exact collapse and shrinking the coordinate neighborhood. For the slope, on $`h=0`$ the transverse equation is $`H_s=g_h H`$ with symmetric part uniformly positive on a late tail. Its inverse propagator contracts. The shape variation satisfies $`X_s=f_x X+f_h H`$ with contracting homogeneous part and $`f_h\to0`$. Variation of constants gives $`XH^{-1}\to0`$. This also proves invertibility of the transverse coordinate change on every sufficiently late section.

## Passage to a fixed exit sphere

Choose a small fixed $`\eta>0`$ and exit at $`|h|=\eta`$. Choose identical local coordinates and exit size for the different incoming launches, reflecting to a common orientation if needed. For every sufficiently large $`S`$ and $`|a|=\eta`$ there is exactly one trajectory of the local graph with exit $`h(S)=a`$. It stays in the chart up to $`S`$. To prove this, solve

```math
 \begin{split}
 x(t)&=e^{-At}\chi(h(0))+\int_0^t e^{-A(t-u)} f_2(x,h,k)(u)\,du,\\ h(t)&=e^{-L(S-t)}a-\int_t^S e^{-L(u-t)}g_2(x,h,k)(u)\,du .
 \end{split} \tag{AD5}
```

Here $`t`$ is a dummy variable for log-radius loss. The two kernel integrals have bounded norms independent of $`S`$. The nonlinear Lipschitz constants on a small ball and the initial slope can be made arbitrarily small. This gives a contraction on a ball with slack by taking $`\chi(0),k_0,\eta`$ sufficiently small. In particular $`|h|`$ is strictly increasing off zero by (AD4). Nearby solutions with $`h(0)\ne0`$ stay in the chart until exit. Indeed contraction of the $`x`$ equation and the bound on $`f_2`$ keep $`x`$ small while $`|h|\le\eta`$, and $`|h|`$ increases at a uniform positive logarithmic rate. Thus the coordinates $`(S,a)`$ account for the entire punctured neighborhood up to a bounded initial part.

There are uniform constants $`c,C>0`$ such that

```math
  |h(t)|\le\eta e^{-c(S-t)},\quad
  |x(t)|+k(t)\le C(e^{-ct}+e^{-c(S-t)}).                       \tag{AD6}
```

The first follows from the radial growth in $`h`$. For the second, absorb a small multiple of $`|x|`$ into the contraction of the stable equation and integrate the other terms, decreasing $`c`$ if needed. As $`S\to\infty`$, on bounded intervals from the start the solution tends to the incoming stable orbit. On bounded intervals measured from the end it tends to the solution on the unstable manifold with $`k=0,h(0)=a`$, defined for $`t\le0`$ in these shifted coordinates. This latter solution is independent of the initial graph. For instance (AD6) gives compactness on translated intervals. In the limit the first equation integrates from $`-\infty`$, with the second still terminating at the specified $`a`$. The same contraction gives uniqueness. The convergence is uniform for $`a`$ on the sphere by taking subsequences with converging parameters.

We include the Jacobian calculation since merely multiplying linear growth factors need not give a limiting probability. At fixed $`t`$ differentiate with respect to $`h(0)`$ and use $`H=\partial h(t)/\partial h(0)`$, $`X=\partial x(t)/\partial h(0)`$. The slope $`P=XH^{-1}`$ satisfies

```math
       P_s=f_xP+f_h-P(g_xP+g_h),\qquad P(0)=\chi'(h(0)).
```

It remains small. The linear operator $`P\mapsto-AP-PL`$ is strictly contracting in Frobenius norm, and the other terms are uniformly small on a small slope ball. The solution of $`H_s=(g_xP+g_h)H`$, $`H(0)=\mathrm{Id}`$, stays invertible. This justifies the slope calculation throughout the passage. The slopes converge on both end collars as above. At the initial end use continuous dependence. On the translated end the bounded solution on $`(-\infty,0]`$ is unique, since differences contract forward at a uniform exponential rate on the small ball. Let

```math
       b(t)=\mathop{\mathrm{tr}}\nolimits(g_xP+g_h)-\Lambda .
```

By (AD4) and (AD6), $`|b(t)|\le C(e^{-ct}+e^{-c(S-t)})`$. Thus

```math
       \det H(S)= e^{\Lambda S}
                  \exp\{c_{\rm in}+c_{\rm out}(a)+o(1)\},         \tag{AD7}
```

where the two constants are integrals of the limiting $`b`$ on the respective half-lines. The error is uniform by cutting off the two exponentially small tails. The outgoing integral is independent of the initial graph.

Let $`x_u(a)`$ denote the limiting exit coordinate in the shifted description. Differentiating the condition $`h(S)=a`$ gives the Jacobian from $`dS\,dA(a)`$ to $`dh(0)`$ as $`(\det H(S))^{-1}(a/\eta)\cdot g(x(S),a,k(S))`$, where $`dA`$ is surface measure. Therefore the exit probability element is

```math
  C_0 e^{-\Lambda S}\,[w(a)+o(1)]\,dS\,dA(a),\qquad
  \begin{cases}
    C_0=p(0)e^{-c_{\rm in}}>0,\\ w(a)=e^{-c_{\rm out}(a)}(a/\eta)\cdot g(x_u(a),a,0)>0 .
  \end{cases}                                                   \tag{AD8}
```

All dependence on the initial density and graph in the leading term is in a scalar. This is why correlations at the starting triangle do not alter the exponent.

## Reading the outcomes of the passage

Normalize the exit to $`r=1`$ by similarity. Its energy is now $`k(S)`$. On a sufficiently small exit sphere none of the normalized states can collapse. Indeed nonzero angular momentum excludes it. At zero angular momentum the quantity $`d=v^2/2-k`$ is close enough to $`\kappa`$ to use (S3). Every collapsing launch there must be direct and thus have $`h=0`$ in (AD4), a contradiction. This reasoning applies also to every limiting exit. Compactness and the escape estimate give simultaneous uniform limits

```math
 m_S(a)\longrightarrow m(a)>0,\qquad b_{i,S}(a)\longrightarrow b_i(a)\ge0
```

for the future minimum radius and binding energies of the normalized exit. They are continuous. Before exit the radius has decreased from the initial section. The compact prefix to that section stays uniformly away from total collision near the reference launch. Hence for large $`S`$ the physical outcomes satisfy

```math
            M=r_0 e^{-S}m_S(a),\qquad
            B_i=r_0^{-1} e^S b_{i,S}(a) .                         \tag{AD9}
```

The second formula is the Newtonian scaling of energy. Contributions to either tail away from sufficiently small launch neighborhoods vanish for all sufficiently small $`\epsilon`$ by compactness and continuity.

In (AD8) set $`u=r_0 e^{-S}/\epsilon`$. Divide by $`\epsilon^\Lambda`$ and pass to the limit. The measure becomes $`C_0 r_0^{-\Lambda}u^{\Lambda-1}w(a)\,du\,dA(a)`$. The first event in (AD2) imposes $`u\le1/m(a)`$, the second $`u\le b_i(a)`$. Uniform bounds on the upper cutoffs give domination, and the threshold graphs have zero product measure. Thus

```math
 \begin{split}
 C&=\frac{C_0}{\Lambda r_0^\Lambda}\int w(a)m(a)^{-\Lambda}\,dA(a),\\ C_i&=\frac{C_0}{\Lambda r_0^\Lambda}\int w(a)b_i(a)^\Lambda\,dA(a).
 \end{split} \tag{AD10}
```

The conditional law is obtained by sampling $`a`$ with density proportional to $`w m^{-\Lambda}`$ and returning the three values $`m b_i`$. Indeed under the first condition the substitution $`x=u m(a)`$ leaves a separate density $`\Lambda x^{\Lambda-1}`$ on $`[0,1]`$. This proves the asserted independence and also $`C_i/C=\mathbb E[(m b_i)^\Lambda]`$ under the limiting law. At a regular placement the finite launch list gives a finite sum of identical laws with different scalar factors. Reflections change neither sizes nor labeled energies.

There is a deterministic estimate behind (AD9). Near a regular launch let $`\rho`$ be the distance of the supplied velocity from that launch in the sampling sphere. Let $`l_-,l_+`$ be the smallest and largest diagonal entries of $`L`$. Then

```math
                c\,\rho^{1/l_-}\ \le\ M\ \le\ C'\rho^{1/l_+}.   \tag{AD11}
```

Indeed $`|h(0)|\asymp\rho`$. The logarithmic derivative of $`|h|`$ is between $`l_-`$ and $`l_+`$ up to an error bounded by $`C(|x|+|h|+k)`$, whose integral is uniformly bounded by (AD6). Integrate to the fixed exit norm and apply (AD9). At a nonregular launch the same inequalities hold locally with $`\rho`$ replaced by the norm of the mismatch evaluated on a fixed ordinary section. For this latter assertion one only needs the growth and stable estimates up to exit, not an invertible change of velocity coordinates. Equivalently, a velocity aiming error can be related to a closest size in the regular case, and a measured matching error suffices even at a fold.

## Why a very tight final binary actually occurs

We must still prove that some $`b_i`$ is positive on an open subset of the exit sphere. We first treat the plane with unrestricted angular momentum. The spatial result then follows by using the same planar trajectory in the spatial problem and openness.

Use the autonomous energy-zero equations (AD3) on normalized states modulo planar rotations, with $`r`$ omitted. They have dimension five. Let $`L_-`$ and $`L_+`$ be the incoming and outgoing equilateral equilibria of the chosen orientation. The unstable manifold of $`L_-`$ has dimension three and its stable manifold dimension two by (AD4). The dimensions are reversed at $`L_+`$. We will pass from the former unstable manifold to an escape using a transverse connection between these equilibria. Binaries are needed only on an ordinary finite continuation after leaving an equilibrium neighborhood, where the regularization applies.

### A transverse connection for all masses

The planar equilateral parabolic orbit with nonzero spin gives the connection. Write the centered unit equilateral placement as $`Y_*`$ in the two complex Jacobi columns and use $`X=r e^{\mathrm i\theta}Y_*`$. With spin $`j_0>0`$,

```math
  r=\frac{j_0^2}{\kappa(1+\cos\theta)},\qquad
  r^2\dot\theta=j_0,\qquad -\pi<\theta<\pi .
```

This follows from the radial Kepler equation. It has $`v\to\mp\sqrt{2\kappa}`$ at the incoming and outgoing ends respectively, with the negative sign at the incoming end. Project away the complex line generated by $`Y_*`$. Its real orthogonal complement is a plane, invariant under the quarter-turn and under the Hessian of $`U`$ at $`Y_*`$. Invariance follows from the radial and rotational eigenvectors given by homogeneity and equivariance. Denote by $`H`$ the Hessian of $`V`$ on that plane, with eigenvalues $`\lambda_1,\lambda_2`$ of sum $`3\kappa`$. The corresponding ambient Hessian is $`H-\kappa\mathrm{Id}`$.

Suppose a tangent is common to the two invariant manifolds along the parabolic connection. Lift the variation at one point to the physical zero-energy flow. For the horizontal part of the position variation write $`\delta X_{\rm hor}=r B(\theta)`$ in that fixed plane. Differentiating Newton's equation and using $`r^2\dot\theta=j_0`$ gives

```math
      B''+B=\frac{O(\theta) H O(\theta)^t}{\kappa(1+\cos\theta)}B, \tag{AD12}
```

where now the derivative is in $`\theta`$ and $`O`$ is planar rotation. In this projection a change of time, radius or overall rotation adds nothing to $`B`$. In particular the horizontal variation is the same whether evaluated at fixed physical or normalized time up to that rotation. More explicitly the normalized shape variation in the frame of the reference orbit is $`O(\theta)^t B`$. A rephasing contributes only to the complex line of $`Y_*`$.

The variation at each end decays in the normalized stable or unstable variables. In log radius the slowest rate on the relevant subspace is $`1/2`$ from spin, the horizontal rates being $`\gamma_i>1/2`$. Thus for any $`\alpha`$ strictly between $`1/4`$ and $`1/2`$, $`B=O(r^{-\alpha})`$ and its log-radius derivative has that same bound. These bounds follow also by the linear integral contraction on a late tail of the hyperbolic graphs. Since $`r`$ is comparable to inverse squared distance to the anomaly endpoint, $`B\in H^1_0(-\pi,\pi)`$, the weighted term $`|B|^2/(1+\cos\theta)`$ is integrable and $`B\cdot B'`$ tends to zero. Multiplication of (AD12) by $`B`$ gives

```math
 Q_H(B)=\int_{-\pi}^{\pi}
 \left(|B'|^2-|B|^2+
   \frac{B^t O H O^t B}{\kappa(1+\cos\theta)}\right)d\theta=0 .  \tag{AD13}
```

There is a direct positivity argument. Decompose $`H`$ as a **strict convex combination** of $`3\kappa P_1`$ and $`3\kappa P_2`$ where $`P_i`$ are its orthogonal eigenprojections of rank one. Each form with $`H`$ replaced by $`3\kappa P_i`$ is nonnegative. Indeed it is the second variation divided by $`j_0`$ of a planar Kepler parabola with periapsis on the $`i`$th axis, applied to the variation $`r B`$. For a compact test this follows by integrating the radial cross term in $`|(rB)^{\displaystyle\cdot}|^2`$ and using $`\ddot r=j_0^2/r^3-\kappa/r^2`$. Positivity itself follows from the square-root lift of the complex Kepler position $`z=u^2`$. On any finite subarc,

```math
 \int(\tfrac12|\dot z|^2+\kappa/|z|)\,dt
       \ge 2\sqrt{2\kappa}\int|\dot u|\,dt .
```

The lift of the parabola is a straight line traversed monotonically, proportional after a fixed rotation to $`1+\mathrm i\tan(\theta/2)`$. It has equality, and small fixed-endpoint variations have the same lifted endpoints. This proves nonnegativity for compact tests. Approximate in $`H^1_0`$ using the one-dimensional Hardy inequality at both endpoints to control the inverse-square weight. Alternatively the above endpoint estimates give the same approximation directly for the variation in question and its compact perturbations.

Both forms must vanish on $`B`$. Polarization against compact tests then shows $`B`$ solves both corresponding linear equations. Subtract them. The matrix $`P_1-P_2`$ is invertible, so $`B=0`$. In the remaining equilateral motion the reduced, scale-free, energy-zero variables lie on a one-dimensional circle given by $`v^2+|w|^2=2\kappa`$ with $`w`$ purely rotational. The nonstationary tangent is precisely the flow direction. Thus the two three-dimensional manifolds meet transversely in the five-dimensional reduced flow.

### Reaching the escaping side

There is an escaping trajectory on the two-dimensional unstable manifold of $`L_+`$. Take the nonrotating ejection whose first line-up is a binary of the largest edge weight $`p_{\max}`$, supplied by Theorem F. By (J2), after this first contact $`v^2/2>\kappa(1+p_{\max})`$. Every Euler potential is at most $`\kappa(1+p_{\max})`$ by testing that ordering at its equal-adjacent-gap shape as in Theorem J. Consequently $`v`$ is unbounded forward. Indeed it is increasing, and if bounded the compactness argument of Theorem L applies after rescaling each state to radius one. The spin here vanishes. A translated limit with constant $`v`$ must be an ordinary central configuration by (AD3) and the isolated-binary clock property. This contradicts the strict bound. For the compactness argument in an infinite future, the bounded regularized time variable runs through an unbounded parameter interval, as proved for the global flow.

At a sufficiently large finite value of $`v`$, normalize by similarity to any fixed large radius $`r_1`$. Then $`D=\sqrt{r_1}v`$ is large, and $`V\ge v^2/2`$ makes one pair arbitrarily close. Its contribution to $`D`$ is small by the inner kinetic estimate. Thus the exterior speed is large, the inner energy is below $`-1`$ and the escape estimate applies with $`\delta=1`$. These are strict tests on an ordinary state. Following any sufficiently close normalized trajectory on this finite segment, including across the binary, gives positive final binding as well.

Transversality of the parabolic connection now supplies points of $`W^u(L_-)`$ following this escaping segment. Here are details of the local inclination argument. In a small neighborhood of $`L_+`$ straighten the local invariant manifolds to the stable $`x`$ and unstable $`y`$ axes. Bring a small two-disk in $`W^u(L_-)`$ transverse to $`W^s(L_+)`$ sufficiently far along the connecting orbit. It is a graph $`x=\chi(y)`$ with arbitrarily small value and slope at the intersection, by contraction of the stable directions and expansion of the projected unstable ones. This last fact also follows from the slope equation for (AD7) in the straightened coordinates. Shrink the disk and fix a small nonzero $`y`$ on the desired outgoing trajectory. Solve the mixed integral equations (AD5) there with an arbitrarily long passage. The same proof works with these stable and unstable linear blocks, by the hyperbolic splitting at $`L_+`$. At exit the stable coordinate tends to zero. The finite strict escape test therefore succeeds for some point on the incoming disk. Taking its earlier exit from $`L_-`$ puts it on the sphere in (AD8) with some $`b_i(a)>0`$. By continuity this holds on an open subset. This proves positivity for freely sampled planar spin and hence also for freely sampled spatial velocities.

For zero spin the rotating connection is unavailable. At equal masses instead use the isosceles trajectory of Theorem O, which belongs to the incoming unstable manifold, crosses a binary and has unbounded increasing $`v`$. The same finite strict escape test works. The incoming unstable graph depends continuously on the masses, and finite regularized transport and strict inequalities persist. This gives the stated neighborhood of equal masses in the zero-spin case and finishes the proof. $`\square`$
