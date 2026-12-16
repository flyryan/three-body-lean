# Sensitivity at closest approach

[Subject index](README.md#exact-lineups-and-close-approaches) · [Reader’s guide](../Prediction.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

<details>
<summary>Definitions and results used below</summary>

* [B · Action, straight paths and the first lineup](collision_minimizers.md)
* [S1–S4 · Excluding an earlier lineup](shape_barrier.md)
* [T · Starting on a line](collinear_launches.md)
* [AD · Near misses and the pair left behind](near_miss_law.md)
* [AG · Following the smallest size reached so far](closest_record.md)

</details>

Consider all ordinary planar or spatial starting positions and velocities, with the masses and $`G`$ fixed positive and centered energy $`E\ge0`$. Continue through isolated binaries. Write $`X`$ for centered mass-orthonormal positions, $`r=|X|`$ and $`D=\dot I/2`$. Define

```math
 t_*=\text{time of minimum size},\quad
 M=\min r,\quad X_*=X(t_*),\quad Q(t)=X(\min(t,t_*)).
```

Count total collision itself as the minimum if it occurs, and use time zero if the motion starts with $`D\ge0`$. By (AG4) these conventions cover every input and give a unique time. This choice lets us discuss the accuracy of an observation even when the exact collision decision is discontinuous.

The characteristic exponents in [Heggie and Sweatman](https://doi.org/10.1093/mnras/250.3.555) are important for questions of sensitivity. We use the incoming equations (AD3) to obtain **two-point** estimates for the nonlinear flow. In particular the comparison can involve two noncolliding inputs, can cross a singularity of the projection to starting positions and can include changes in angular momentum.

## Local regularity

**Theorem AM.** At any starting state, the following exponents hold on a neighborhood in the indicated data space. A displayed number means a Hölder estimate with that exponent. The norm of a difference of $`Q`$ is the supremum over all $`t\ge0`$. In the first row the time and endpoint are locally analytic when $`D(0)\ne0`$.

| Reference motion | $`M,X_*`$ | $`t_*`$ | $`Q`$ |
|---|---:|---:|---:|
| No total collision | $`1`$ | $`1`$ | $`2/3`$ |
| Total collision of Lagrange type | $`1/\gamma`$ | $`C^{1,\,3/(2\gamma)-1}`$ | $`2/3`$ |
| Total collision of Euler type | $`1/\gamma`$ | $`3/(2\gamma)`$ | $`1/\gamma`$ |

For Lagrange use $`\gamma=\gamma_2`$ of (AD1), and for Euler use the force ratio $`\rho=\lambda/U`$ from Theorem B in the actual ordering. Thus

```math
 \begin{array}{ll}
 L:\ \gamma=(1+\sqrt{1+8\lambda_2/\kappa})/4,
       & (1+\sqrt{13})/4\le\gamma<3/2,\\ E_u:\ \gamma=(1+\sqrt{1+8(1+2\rho)})/4,
       & 3/2<\gamma<(1+\sqrt{137})/4 .
 \end{array}                                                      \tag{AM1}
```

Every genuinely noncollinear collapse is of Lagrange type. In **time alone**, $`Q`$ is $`2/3`$-Hölder in every row with uniform local constants. All the upper estimates apply also to the individual physical positions with their drifting center. At the energy boundary derivatives are understood from the allowed side.

The size and endpoint exponents at either collision type are sharp at **every** such motion, allowing variations of initial state at the same energy. The time exponents there are sharp for generic masses, also at every such motion for those masses. More precisely, the possible exceptional triples lie in a relatively closed set of measure zero in the positive mass cone, and the Lagrange time estimate is sharp in particular at equal masses. At each regular launch of (AD1) the Lagrange sharpness statements require only variations of velocity on the fixed-energy zero-spin sphere. For $`Q`$ the Lagrange time-variable example and the Euler endpoint example give sharp joint exponents. In particular no larger universal exponents for $`M,X_*,Q`$ in the data than $`4/(1+\sqrt{137})`$, or for $`t_*`$ than $`6/(1+\sqrt{137})`$, work over all positive masses. Here constants can depend on the masses and neighborhood.

### Ordinary intervals and binary encounters

At an ordinary turn, use the analytic equation $`D=0`$ with strictly positive derivative. At a binary of pair $`i,j`$ the same argument works in a regularizing time with $`dt/ds=|q_i-q_j|`$. Indeed $`D`$ is analytic there and $`D_s=Gm_i m_j>0`$ at contact. In particular the **time and positions of the minimum** are analytic even when the turn itself is a binary, provided it is reached after the initial time. The norm $`M`$ then has positive argument. At an initial turn clipping to zero preserves Lipschitz continuity.

For the whole finite prefix through such a turn, cover the finitely many binary points by short regularized pieces with ordinary overlap. Locally in a piece write the pair by the quadratic Levi-Civita or spatial lift of a variable $`u`$ with nonzero derivative at contact. One component derivative stays separated from zero. An interval of parameter length $`l`$ has physical duration $`\Delta=\int|u|^2 ds\ge c l^3`$ by comparison with a scalar function of slope bounded below in absolute value. For instance integrate the squared difference of that component at two parameter values and divide by $`2l`$. The displacement is bounded by $`C(\Delta+\int|u|\,ds)\le C' \Delta^{2/3}`$ by Cauchy-Schwarz. Times and positions at fixed regularized parameter vary by $`O(\delta)`$ for data distance $`\delta`$. Matching at the same parameter and correcting the time by the above estimate gives joint $`2/3`$-Hölder control. Clipping each time at its nearby turn preserves the estimate. This proves the first row and covers the initial compact prefix in each of the other rows. All finite transports between ordinary sections, including their times, are analytic by the ordinary endpoints of the clock inversions.

## Uniform estimates on a shrinking tail

Choose a late fixed incoming radius $`r_0`$ with $`D<0`$ at the reference collapse. In a neighborhood the analytic prefix to this section has no earlier minimum. The radial variable $`s=\log(r_0/r)`$, scaled energy $`k=Er`$ and inward speed $`v`$ are as in (AD3). The physical time element is

```math
          r_0^{3/2} e^{-3s/2}G_0\,ds,\qquad G_0=1/(-v).
```

Here $`-v`$ is bounded above and away from zero in the chosen chart.

At Lagrange use precisely (AD4), including the vertical velocities. At Euler choose the two Jacobi columns along the occupied and unoccupied directions of the force pencil. The first column of $`Y=X/r`$ is near a unit vector. Use a moving orthonormal frame with first axis along it and zero rotation within its perpendicular space. Explicitly for the unit vector $`n`$ use the skew matrix $`n_s n^t-n n_s^t`$ in space. This is an analytic reconstruction equation. In this frame the second column supplies one longitudinal variable and $`d-1`$ perpendicular variables in ambient dimension $`d`$. Keep also the $`d-1`$ components of the velocity of the first axis. The length of the first column is the positive square root given by normalization. These coordinates and the frame give a smooth local description without assuming a free rotation action at a line.

The spherical potential Hessian in the second column has entries $`U+2\lambda`$ longitudinally and $`U-\lambda`$ perpendicularly. Each pair contributes the second derivative of an inverse distance, with ratio $`2:-1`$ on these directions, and normalization adds $`U`$. The cross terms with tilting the first column vanish because the occupied axis is an eigenvector. Rotation of that axis has zero spherical Hessian. Hence in $`s`$ the two longitudinal roots are $`\gamma,1/2-\gamma`$. For each perpendicular second-column component the roots are

```math
              (1\pm\sqrt{9-8\rho})/4 .
```

Both have positive real part. Each axis-velocity component has root $`1/2`$. These equations follow by linearizing $`Y_s=P`$, $`P_s=P/2+\nabla_S^2 V\,\delta Y/(2U)`$ at rest in the normalized dynamics. The frame derivatives in the acceleration introduce only quadratic corrections.

For clarity the force ratio used here satisfies $`1<\rho<8`$. Compare the Euler parameter in [Zhou and Long](https://arxiv.org/pdf/1510.06822#page=2). Reverse the ordering if needed so adjacent gaps are $`1,x`$ with $`x\ge1`$ and masses $`a,b,c`$. Put $`G=1`$ for this calculation. The occupied eigenvalue is $`\mu=a+b+c/(1+x)^2-c/x^2`$ before normalizing size. Relative accelerations give

```math
 c=\frac{a x^3(x^2+3x+3)+b(x^3-1)(x+1)^2}{3x^2+3x+1}.
```

The trace is $`L=a+b+(b+c)/x^3+(a+c)/(x+1)^3`$, and $`\rho=L/\mu-1`$. Substitution gives

```math
\begin{split}
 x^2(x+1)^2(L-2\mu)&=a x^2(x^2+3x+3)+b(x+1)(x^3-1),\\ x^2(x+1)^2(3x^2+3x+1)(9\mu-L)/2
 &=a x^2(x-1)^2(2x+1)(x+2)+b\,P_6(x),
\end{split}
```

where $`P_6`$ has descending coefficients $`(2,11,19,22,24,16,4)`$. Both expressions are positive. For $`(1,b,1)`$, $`\rho=(b+2)/(b+1/4)`$ approaches eight as $`b`$ decreases to zero.

The stable graph for Euler is the one in the collinear subspace, including the variable $`k`$. Indeed this invariant subspace already supplies the full stable dimension by the preceding eigenvalues and the graph construction of Theorem T. This also proves rigidity of the Euler approach. The standard central-configuration limit for total collapse places the normalized motion at one of these two types, with shape velocity tending to zero. The frame above needs convergence only modulo rotations. At Euler the stable graph forces an exactly fixed line, then backward continuation keeps the ordering even at binary encounters.

Straighten the stable graph and split the linearization as in (AD4), with coordinates $`x,h,k`$ and stable block $`-A`$, unstable block $`L_+`$. At Euler take a norm making the symmetric part of $`L_+`$ strictly positive. This is possible even at the double transverse root by scaling the Jordan off-diagonal. The top root $`\gamma`$ is semisimple in both cases and
$`\|\exp(sL_+)\|\le C e^{\gamma s}`$ for $`s\ge0`$. The estimates (AD6) follow exactly by the stable contraction and radial growth of $`|h|`$, without any graph assumption on the initial variations. In particular on every portion ending at or before exit from $`|h|<\eta`$,

```math
 \int_0^S (|x|+|h|+k)\,ds\le C,\qquad
 \|\partial Z(s)\|\le C e^{\gamma s},\qquad
 \|\partial^2 Z(s)\|\le C e^{2\gamma s}.                        \tag{AM2}
```

Here $`Z`$ includes the frame and derivatives are in initial data. Indeed the reduced variational generator differs from its constant linearization by a perturbation of bounded integral. Variation of constants and Gronwall give a propagator bound $`C e^{\gamma(s-u)}`$. Integrating the quadratic second-variation forcing gives the second bound. The frame is reconstructed by a skew equation with generator vanishing at the equilibrium, analytic in the reduced variables. Differentiating it and integrating the first and second variations gives the same bounds. At $`E=0`$ take a coordinate chart with energy as one coordinate, possible since the relative velocity is nonzero. Estimates up to this flat boundary suffice for the mean-value arguments.

### What can happen after exit?

Use a small fixed annulus $`0<\eta_1\le|h|\le\eta_2<\eta`$. For initial states sufficiently close to the reference, any passage through the annulus occurs arbitrarily late in $`s`$. Normalize its state by similarity to $`r=1`$. The accumulation points as the data tend to the reference belong to the local unstable manifold with $`k=0`$, by (AD6) and the shifted-interval argument of (AD5). They form a subset of a compact part of this manifold.

For Lagrange these states all have an ordinary or binary minimum at positive size, by (S3) and the exit argument for (AD9). Therefore all normalized endpoint and time functions are analytic with uniform bounds on two derivatives near this compact set. For Euler, every such limit has $`v^2/2<U`$. On the zero-energy unstable branch $`v`$ has increased strictly from $`-\sqrt{2U}`$ by (AD3), since a constant branch cannot reach the annulus. The strict inequality holds with a uniform margin. A wholly collinear collapse from nearby states would have the same ordering and would require $`v^2/2-k\ge U`$ by monotonicity on the incoming portion and the Euler limit. Thus any total collision from the Euler exit neighborhood must be of **Lagrange** type. Prove the Lagrange row first. Its estimates and the first row then apply on a finite cover at the Euler exit, giving a uniform Lipschitz bound for time and Hölder exponent $`1/\gamma_2`$ for the size and centered endpoint. Compactness allows a uniform estimate also for pairs of points in different charts by handling differences bounded away from zero separately.

### A convergent sum for the time and endpoint

Choose $`b>0`$ sufficiently small and a smooth cutoff $`\chi(h)`$ decreasing with $`|h|`$, equal to one up to $`\eta/4`$ and zero from $`\eta/2`$ onward. Take $`b`$ so the norm grows by a factor less than $`3/2`$ per step within the chart. Use $`s_j=jb`$, $`\chi_j=\chi(h(s_j))`$, $`w_j=\chi_j-\chi_{j+1}`$. Start with $`\chi_0=1`$. Stop forming terms when $`\chi_j=0`$ and set all later terms to zero. At fixed $`j`$ the terms extend smoothly across cutoff boundaries whenever the normalized functions in them are smooth. This follows from the overlap before leaving the chart and the flat cutoff. Each nonzero $`w_j`$ is supported in the fixed annulus $`[\eta/6,\eta/2]`$ at the beginning of its step.

Write $`\tau_j,m_j,Y_j`$ for time to minimum, minimum size and centered endpoint from the state at $`s_j`$ normalized to unit size, in physical axes. With $`t_0`$ the flight time to $`r_0`$,

```math
\begin{split}
 (M,X_*)&=r_0\sum_{j\ge0} w_j e^{-s_j}(m_j,Y_j),\\ t_*-t_0&=r_0^{3/2}\sum_{j\ge0} e^{-3s_j/2}
 \left[\chi_{j+1}\int_0^b e^{-3u/2}G_0(s_j+u)\,du
                       +w_j \tau_j\right].
\end{split} \tag{AM3}
```

For a finite exit, this averages identical decompositions at successive possible cutting points, since the total weight at later indices is $`\chi_{j+1}`$. On $`h=0`$ all $`w_j`$ vanish, leaving exactly the convergent time integral.

For Lagrange an individual summand and its first two derivatives are bounded by $`C e^{(l\gamma-a)s_j}`$, $`l=0,1,2`$, with $`a=1`$ for the endpoint and $`a=3/2`$ for time. This follows from (AM2) and the smooth exit bounds. For two inputs distance $`\delta<1`$ split the sum at $`s=\gamma^{-1}\log(1/\delta)`$. Before the split bound differences by $`\delta`$ times the first derivative, after it by twice the term bound. The geometric sums give $`\delta^{1/\gamma}`$ for the endpoint. For time the first derivative series converges uniformly. Apply the split to this derivative to obtain $`C\delta^{3/(2\gamma)-1}`$. In particular the derivative at total collision is obtained by differentiating the initial flight and the **full incoming time integral** along the reference, since each finite cutoff is constant there.

At Euler a summand difference is bounded by

```math
 C e^{-a s_j}\min(1,(\delta e^{\gamma s_j})^p)
```

with $`p=1/\gamma_2`$ for $`a=1`$ and $`p=1`$ for $`a=3/2`$. To see the bound when $`\delta e^{\gamma s_j}`$ is small, continue along the short segment of starting data using (AM2) until the cutoff is identically zero or the whole segment is covered. The step has fixed slack before the chart boundary, and all active normalized exit data lie in the compact neighborhood just described. The smooth factors obey the Lipschitz estimate, which implies the weaker exponent as well. Since $`p\gamma>a`$ for both, the same split gives $`C\delta^{a/\gamma}`$. This proves the estimates for the time and endpoint.

## Positions before and at closest approach

First obtain a $`2/3`$-Hölder bound in physical time alone, uniform over the neighborhood. It holds on the prefix, and on the shrinking portion because $`|\dot X|\le C r^{-1/2}`$ and $`-(r^{3/2})^{\displaystyle\cdot}`$ is bounded above and away from zero. Integrating from the smaller-radius end bounds the displacement by $`C\int_0^\Delta u^{-1/3}du`$. At the exit it follows from the compact normalized cover, first for Lagrange and then for Euler. The exponent $`2/3`$ makes this estimate invariant under similarity. Concatenation uses a bounded number of such portions.

Match two inputs at equal $`s`$ up to the first hit of $`|h|=\eta/3`$ by either input, or up to $`s_c=\gamma^{-1}\log(c/\delta)`$, whichever comes first. Here $`c>0`$ is sufficiently small, so (AM2) and the available chart margin apply also on a joining segment. At equal $`s`$ the position error is at most $`C\delta e^{(\gamma-1)s}`$, and the difference of clock readings is at most

```math
    C\delta\left(1+\int_0^s e^{(\gamma-3/2)u}du\right).
```

The time-only estimate corrects the latter error to a position error bounded by $`C\delta^{2/3}`$ at Lagrange and $`C\delta^{1/\gamma}`$ at Euler. This gives the desired bound through the first cutting time, also covering mismatches across the initial section by the prefix estimate. If $`s_c`$ was reached, all remaining centered positions are bounded by $`r_0 e^{-s_c}`$ once each trajectory has reached its cut. If the annulus was reached earlier, both normalized states at the cut are within $`C\delta e^{\gamma s}`$ of each other near the compact exit set. Compare their stopped trajectories at equal elapsed time from the cut. The bound is

```math
               C e^{-s}(\delta e^{\gamma s})^{2/3},
```

using the normalized first row at Lagrange and the first two rows at Euler. A shift between the two cutting times is covered by the time-only estimate, including the interval between cuts. This completes the proof for $`Q`$. Adding the affine center evaluated at the stopped time preserves all stated bounds.

## Leading terms and sharpness

There is a useful directional form. Take a smooth one-parameter variation of a collapsing input with signed parameter $`\epsilon`$, using allowed energies. On a late section let $`Z`$ now denote only the reduced variables $`(x,h,k)`$ and let $`\Pi`$ project to the fastest eigenspace. Put

```math
        a=\lim_{s\to\infty} e^{-\gamma s}
                \Pi\partial_\epsilon Z(s,0).
```

The limit exists and the remaining components after this rescaling tend to zero. Indeed along the reference the variational generator differs from the limiting one by an exponentially decaying matrix. Integrate on the fastest block using (AM2), and on slower blocks use their strict exponential gap. On variations of the initial fastest coordinate the map to $`a`$ is arbitrarily close to identity on a sufficiently late section, since the integral of the perturbation on the reference tail tends to zero. The equation for $`\partial h`$ there is independent of the variations of $`x,k`$ as $`h=0`$. Thus any $`a`$ can be prescribed, even with energy fixed, by using the section and transporting back for the fixed reference flight time. At regular launches of (AD1) the same holds with positions fixed on the zero-spin sphere, using its invertible mismatch differential.

Let $`a\ne0`$, $`S=\gamma^{-1}\log(1/|\epsilon|)`$, and take a fixed sufficiently negative number $`b`$. On $`s\le S+b`$ the varied solution stays in the chart by the derivative bound and continuation with slack. At $`s=S+t`$ it tends on compact $`t\le b`$ intervals to the zero-energy strong unstable solution $`Z_{\pm a}`$ characterized by

```math
          Z_A(t)=e^{\gamma t} A+O(e^{2\gamma t})
                        \quad(t\to-\infty).                     \tag{AM4}
```

Here $`\pm`$ is the sign of $`\epsilon`$, and the vector $`A`$ is included in the full space by the fastest block. For existence take translated subsequential limits, using the Taylor remainder $`C\epsilon^2 e^{2\gamma s}`$ from (AM2) and exponential decay of the reference. For uniqueness propagate a difference from time $`u`$ by $`C e^{\gamma(t-u)}`$, using the integrable nonlinear error of the two solutions. The initial difference is $`O(e^{2\gamma u})`$ and $`u`$ can tend to $`-\infty`$. At Euler this solution lies in the collinear subspace by the same construction in that subspace. It cannot approach total collision after the cut because $`v^2/2<U`$. At Lagrange use the mismatch and (S3). Thus the cut at fixed $`b`$ has positive normalized minimum in either case.

With $`m,\tau`$ the normalized minimum and remaining time functions, put $`G_*=1/\sqrt{2V_*}`$, where $`V_*=\kappa`$ or $`U`$. Then

```math
 \begin{split}
 \lim_{\epsilon\to0^\pm}\frac{M(\epsilon)}{r_0|\epsilon|^{1/\gamma}}
      &=e^{-b}m(Z_{\pm a}(b))>0,\\ \lim_{\epsilon\to0^\pm}
 \frac{t_*(\epsilon)-t_*(0)-\epsilon L_0}{r_0^{3/2}|\epsilon|^{3/(2\gamma)}}
      &=C(\pm a),\\ C(A)&=\int_{-\infty}^b e^{-3t/2}
                  [G_0(Z_A(t))-G_*]\,dt\\ &\hspace{8mm}+e^{-3b/2}\,[\tau(Z_A(b))-2G_*/3],
 \end{split} \tag{AM5}
```

where $`L_0=t_*'(0)`$ at Lagrange and $`L_0=0`$ at Euler.

For the first limit use similarity at $`S+b`$. For the second subtract the reference integral up to that cut, and its linear variation at Lagrange. The analytic prefix remainder is negligible. In the translated integral the dominating bound at Lagrange is $`C e^{(2\gamma-3/2)t}`$ by (AM2), and at Euler it is $`C e^{(\gamma-3/2)t}`$. The linear term at Lagrange tends pointwise to zero in the shifted integrand because $`\partial G_0`$ annihilates the fastest eigenspace at the equilibrium. This follows directly from $`G_0^2=(1+|P|^2)/(2(V+k))`$ and stationarity of $`V`$. For the subtracted tail beyond the cut use the reference solution and (AM2), with integrable majorant $`C e^{(\gamma-3/2)t}`$ on $`[b,\infty)`$ for the Lagrange first variation. This proves (AM5) and shows independence of the cut. Translation in (AM4) gives $`C(cA)=c^{3/(2\gamma)} C(A)`$ for $`c>0`$.

The first limit proves the size and endpoint sharpness since $`|X_*|=M`$, and the same estimate at late observation times applies to $`Q`$. The bound in time cannot improve beyond $`2/3`$ at total collapse, by the incoming law for $`r^{3/2}`$. We give examples proving the second limit can have nonzero coefficient. This last point is necessary since a power bound alone permits cancellation.

### A triangle with a rigorously positive delay

Set $`G=m_1=m_2=m_3=1`$, $`E=0`$, $`r(0)=1`$. Use the isosceles mass-orthonormal columns $`r(\cos\theta\,e_1,\sin\theta\,e_2)`$, for an orthonormal pair $`e_1,e_2`$ and the first column along the base. Set $`\theta=\pi/4-u`$ and start from $`u=0`$. Put $`p=-v/\sqrt{2\kappa}`$ and $`w=u_\tau/\sqrt{2\kappa}`$, with $`w(0)=\epsilon>0`$ and $`p(0)=\sqrt{1-\epsilon^2}\ge99/100`$. The reference homothety has time $`T_0=2/(3\sqrt{2\kappa})`$. Along the varied path up to $`u=2`$, strictly before the binary at $`3\pi/4`$,

```math
 \begin{split}
 F(u)&=\tfrac13[(1+\sin 2u)^{-1/2}+2(1-\sin(2u)/2)^{-1/2}],\\ w&=\sqrt{F-p^2},\qquad p_u=-w/2,\qquad
                 (\log r)_u=-p/w .
 \end{split} \tag{AM6}
```

In particular $`w>0`$ since $`F\ge1`$ and $`p`$ decreases until the turn. We verify $`p>1/4`$ all the way to $`2`$. Also $`p\le\cos(u/2)`$ by differentiating $`\arccos p`$. Integrating the clock together with $`(r^{3/2})^{\displaystyle\cdot}=-p/T_0`$ gives

```math
 \frac{t(2)-T_0}{T_0 r(2)^{3/2}}
 =-1+\frac32\int_0^2 (r(u)/r(2))^{3/2}\frac{1-p}{w}\,du
 >1/5 .                                                        \tag{AM7}
```

Here $`t(2)`$ is elapsed physical time at angle loss two.

These last strict inequalities have a finite rational certificate. Divide $`[0,2]`$ into $`n=128`$ or $`256`$ cells of width $`h=2/n`$. Enclose $`\sin(2u)`$ at each midpoint with its degree-32 Taylor polynomial and absolute remainder $`|2u|^{33}/33!`$, then add $`[-h,h]`$. This gives an upper bound $`F_j`$ by interval operations. Starting with $`l_0=99/100`$ use

```math
  a_j=l_j-h\sqrt{F_j}/2,\qquad
  l_{j+1}=l_j-h\sqrt{F_j-a_j^2}/2 .
```

Each $`a_j>0`$ by the calculation, so the first estimate supplies positivity on the whole cell and the second a refined lower bound. Take $`c_j`$ to be the cosine upper bound at the left endpoint divided in angle by two, clipped to one. Since $`(1-p)/\sqrt{F_j-p^2}`$ decreases with $`p`$, the integral including the factor $`3/2`$ is bounded below by

```math
 \sum_j\frac{3h(1-c_j)}{2\sqrt{F_j-c_j^2}}
         \prod_{i>j}\left(1+\frac{3h l_{i+1}}{2\sqrt{F_i-l_{i+1}^2}}\right).
```

The product uses only later whole cells and $`e^z\ge1+z`$. The check in **verify_turn_regularity.py** uses outward 128-place dyadics. It gives $`l_n>0.266`$ and sum $`>1.265`$ for 128 cells, $`l_n>0.279`$ and sum $`>1.347`$ for 256. It also checks the force-pencil identities symbolically.

Here $`a\ne0`$ in (AM4). A nonzero horizontal velocity change at the fixed pole excites the growing mode, since the decaying eigenspace is a graph over shape. Also $`L_0=0`$ by the derivative formula at the homothety, starting the clock integral right at the pole with $`k=0`$. Therefore (AM7), $`r(2)\ge M`$ and (AM5) give $`C(a)>0`$. For example the equal-mass size and residual-time powers are

```math
           4/(1+\sqrt{13})\quad\text{and}\quad 6/(1+\sqrt{13})
```

respectively. The latter is strictly between one and two.

### A line with an arbitrarily light middle body

Take ordered masses $`(1,m,1)`$, $`0<m\le1/2500`$. Start at the Euler shape with unit size and zero energy. Use the analogous longitudinal angular velocity perturbation $`w(0)=\epsilon>0`$, with $`U`$ in place of $`\kappa`$ in the definitions above. The centered line coordinates can be chosen as

```math
 (q_3-q_1)/\sqrt2=r\cos\theta,\qquad
 \sqrt{2m/(m+2)}\,(q_2-(q_1+q_3)/2)=r\sin\theta .
```

The ordering interval is $`|\theta|<\theta_0=\arctan B`$, $`B=\sqrt{m/(m+2)}`$. Unfold the angle by reflection at each binary, measuring increasing arc length $`u`$ from the central point. Equations (AM6) hold with

```math
 F=\frac{\sec\theta}{1+4m}
                   \left(1+\frac{4m}{1-\tan^2\theta/B^2}\right)\ge1 .
```

The inequalities hold across binaries by integrating to both ends. Indeed $`p,r`$ are continuous there, $`w`$ has an integrable inverse-square-root singularity in angle, and the quadratic collision law gives the reflection. Off the ends $`w>0`$ up to $`p=0`$, which is reached by $`u\le\pi`$ because $`(\arccos p)_u\ge1/2`$. For fixed $`m,\epsilon>0`$ the number of such contacts is finite and $`r`$ stays positive since $`w\ge\epsilon`$.

With $`T_0=2/(3\sqrt{2U})`$, $`p_0=p(0)\ge99/100`$ and $`u_*`$ the angle at the turn, changing variables to $`p`$ yields

```math
\begin{split}
 1+\frac{t_*-T_0}{T_0 M^{3/2}}
 &=3\int_0^{p_0} (r/M)^{3/2}\frac{1-p}{F-p^2}\,dp\\ &\ge 3\left(\log(1+p_0)-\tfrac12\int_0^{u_*}\sqrt{F-1}\,du\right).
\end{split}
```

Indeed discard the factor $`(r/M)^{3/2}\ge1`$, write $`(1-p)/(F-p^2)=(1-(F-1)/(F-p^2))/(1+p)`$ and use $`|dp|=w\,du/2`$.

By convexity of the tangent on the positive half interval, $`|\tan\theta|/B\le|\theta|/\theta_0`$. Also $`\sec\theta\le\sqrt{1+B^2}\le1+m/4`$. Thus $`F-1\le7m/(1-(\theta/\theta_0)^2)`$. The integral of the square-root majorant over a period of length $`2\theta_0`$ is $`\pi\theta_0\sqrt{7m}`$. Bounding the partial last period by a full one gives an integral at most $`\pi(\pi/2+\theta_0)\sqrt{7m}<2/5`$. Since $`\log(1+p_0)\ge 2p_0/(2+p_0)>13/20`$, the normalized delay is greater than $`1/3`$. At the reference the longitudinal variation has nonzero fastest component by the two distinct longitudinal roots. This proves Euler time sharpness in this family, including mass ratios arbitrarily close to the limiting exponent in (AM1). In particular $`t_*`$ can fail even to be Lipschitz.

### Generic sharpness of the time law

For an Euler ordering the fastest eigendirection is simple throughout the mass cone. At Lagrange it is simple on the cone minus the equal-mass ray, a connected domain. At each point of either domain choose a local analytic unit fastest vector $`A`$ in the physical tangent coordinates, including the velocity specified by that mode. The equilibrium and coefficients vary analytically. For Euler this follows also by strict positivity of the longitudinal potential second derivative and the implicit function theorem. We claim that

```math
                           C(A)^2+C(-A)^2                       \tag{AM8}
```

is real analytic. The sign choice drops out and rotations of the frame leave the clock unchanged.

For the analytic dependence in (AM4), one can work directly with local coordinates about the normalized rest point at $`k=0`$, without straightening a graph. Write the equation as $`Z'=LZ+N(Z)`$ with $`N=O(|Z|^2)`$. For a sufficiently negative $`b`$, solve on $`(-\infty,b]`$

```math
 Z(t)=e^{\gamma t} A+\int_{-\infty}^t e^{L(t-u)}N(Z(u))\,du .
```

Choose $`\alpha<\gamma`$ near its real reference value so that $`2\alpha>\max(\gamma,3/2)`$. On a small complex parameter neighborhood the propagator grows at most like $`C e^{\gamma' s}`$, $`s\ge0`$, with $`\gamma'<2\alpha`$, and $`\mathop{\mathrm{Re}}\nolimits\gamma>\alpha`$. In the norm $`\sup e^{-\alpha t}|Z(t)|`$ the integral has Lipschitz bound $`O(e^{\alpha b})`$ on a fixed bounded ball. Thus iteration converges holomorphically, and on real parameters the same equation gives the characterization (AM4) by taking the weight $`\gamma`$ itself. The clock difference at $`k=0`$ is quadratic in $`Z`$. Hence its integral in (AM5) is locally uniformly convergent in the complex neighborhood. The finite remainder $`\tau`$ is analytic, including at a binary turn by the initial argument. Local definitions agree by uniqueness and independence of the cut. This proves (AM8).

The line example shows that (AM8) is not identically zero for any ordering, by permutation. For the triangle example take nearby masses $`(1,1,m)`$ with $`m<1`$, the equal masses on the base. The isosceles meridian is the fast direction there. Indeed $`\tan^2\theta_*=3m/(2+m)`$ at the equilateral shape and the horizontal Hessian in this unit direction is $`9\kappa/(2(2+m))>3\kappa/2`$. To see the value, the logarithmic derivatives of the base and other lengths are $`-\tan\theta_*`$ and $`\tan\theta_* /(2m)`$, respectively. The Hessian is $`3\kappa`$ times their mean square with weights proportional to $`1,m,m`$, by the fixed mean squared length. The same integral contraction applies up to equal masses on this meridian. By (AM7) continuity gives nonvanishing at nearby unequal mass ratios. Each nontrivial analytic zero set has measure zero. Taking the union for the three Euler orderings and the Lagrange case, adding the equal-mass ray if necessary for relative closedness, proves the generic statement. The two-sided choice of sign in (AM5) means that a single nonzero coefficient suffices. $`\square`$
