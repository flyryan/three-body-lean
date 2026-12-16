# Zero energy without a lineup

[Subject index](README.md#starting-velocities-and-first-lineups) · [Reader’s guide](../Prediction.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

<details>
<summary>Definitions and results used below</summary>

* [C · Action, straight paths and the first lineup](collision_minimizers.md)
* [F · First lineups for unequal masses](shape_rays.md)
* [G · Motion between two prescribed shapes and sizes](gram_arcs.md)
* [H · Positive energy without a lineup](escape_rays.md)

</details>

Let $`Q`$ be an arbitrary fixed noncollinear configuration of three positive masses. Remove center-of-mass motion. We seek the velocities of energy and angular momentum zero whose forward orbit stays noncollinear forever. This is an initial velocity problem, with the initial triangle fixed in physical space. In particular a rigid rotation of the whole future about the center is not an extra parameter.

**Theorem I.** There is exactly one such velocity with equilateral limiting shape. If all Euler orderings have $`\lambda>9U_*/8`$, this is the whole list. Otherwise one ordering has $`\lambda\le9U_*/8`$. There is then **a closed interval of velocities**, one end the equilateral-limit velocity. Every other point gives the same Euler limiting shape. Those other points are parametrized bijectively by a real coefficient $`a\in[0,\infty)`$, including at the critical masses. As $`a\to\infty`$ the initial velocity tends to the equilateral-limit velocity.

Here is a definition of $`a`$ independent of time origin and choice of frame. Choose orthonormal relative columns so that the occupied Euler direction in the column space comes first. Project the second physical column of $`X`$ perpendicular to the first and write its length as $`d(t)`$. Put

```math
      \Delta=1-8(\lambda/U_*-1),\qquad
      \delta=\frac{1-\sqrt{\Delta}}6 .
```

On the Euler family the coefficient is

```math
 a=
 \begin{cases}
 \displaystyle\lim_{t\to\infty}\frac{d(t)}{t^{2/3-\delta}},
                     &\Delta>0,\\[6pt]
 \displaystyle\lim_{t\to\infty}\frac{d(t)}{\sqrt t\log t},
                     &\Delta=0 .
 \end{cases}
 \tag{I1}
```

Choice of a positive constant time unit inside the logarithm has no effect. At $`a=0`$ the transverse length is of smaller order. At $`\Delta=0`$ it is then $`O(\sqrt t)`$.

The same classification by limiting data holds for **minimizing Gram rays** from any starting Gram matrix. In particular from total collision the equilateral limit gives the equilateral homothety and, on the passing side, the datum $`a=0`$ gives the Euler homothety. Every $`a>0`$ gives the single exceptional shape ray of Theorem F at one definite scale. This conclusion includes a nonzero logarithmic coefficient at equality.

The proof uses the endpoint and mixing lemmas of Theorem G. Relevant context includes [da Luz and Maderna on free-time minimizers](https://doi.org/10.1017/S0305004113000650), [Moeckel, Montgomery and Sánchez Morgado on the spiraling range](https://arxiv.org/abs/1705.00723) and [Moeckel on the isosceles case](https://par.nsf.gov/servlets/purl/10142537). The issue here is the entire set of velocities for a fixed starting configuration, with orientation at infinity left free.

## The possible limits

Take a minimizing Gram ray of energy zero. Its growth is $`O(t^{2/3})`$ by (G2)–(G3). The identity $`I''=2U\ge2\kappa/\sqrt I`$ makes $`I'`$ eventually positive and $`I\ge c t^{4/3}`$ for all sufficiently large $`t`$. Indeed integrating the lower bound using the upper growth gives $`I'\ge c' t^{1/3}`$ there. Also $`I'\le C t^{1/3}`$ by (G2) and $`K=U`$. Consequently $`v=\sqrt r\,\dot r`$ stays between two positive constants and $`\tau=\int dt/r^{3/2}`$ diverges to infinity.

The compact argument of Theorem C gives one central Gram limit with $`r^3/t^2\to 9U_*/2`$, $`v\to\sqrt{2U_*}`$ and normalized shape velocity tending to zero. Every ray has $`\mathcal Q_X\ge0`$ on compact supports. This follows from factorization on full-rank arcs and the perpendicular test on a collinear minimizer. Thus a strict violation of the spectral threshold excludes that Euler limit at infinity. In particular there are at most two possible limiting Gram shapes.

## Asymptotic rates, including a double root

Put $`s=\log t`$, $`Z=t^{-2/3}X`$. As in the analytic direct-velocity proof, primes now denote $`s`$ derivatives and

```math
               Z''+\tfrac13 Z'=\tfrac29 Z-ZL(Z).
 \tag{I2}
```

The convergence just proved gives $`Z^tZ\to Z_*^t Z_*`$, $`Z'\to0`$, with $`Z_*`$ a central representative of norm $`(9U_*/2)^{1/3}`$. The zero-spin quotient is smooth even at a regular collinear shape if one keeps the **signed** transverse column. In a plane choose

```math
       Z=O(\phi)\begin{pmatrix}u&b\\0&w\end{pmatrix},
       \qquad u>0,\qquad
       \phi'=\frac{w b'-b w'}{u^2+b^2+w^2},
 \tag{I3}
```

where $`O(\phi)`$ is planar rotation. The first column fixes the angle and the last relation is zero spin. Coordinates $`(u,b,w)`$ and their three velocities are smooth near the limiting configuration, since the first column is nonzero there. A rotation of the relative column basis has already put the occupied Euler direction first. For a noncollinear ray choose the physical orientation giving $`w>0`$. For a collinear ray take $`w=0`$.

At the equilateral limit the reduced linearization is that of the analytic velocity graph. Its three decaying roots have real parts strictly below $`-1/3`$. The hyperbolic stable manifold estimate in the variable $`s`$ therefore gives
$`Z=Z_*+O(e^{-d s})`$ after a constant rotation for some $`d>1/3`$. The angle has a limit with the same error by (I3). One can use the integral contraction in the analytic velocity proof with time reversed. It follows that any two such rays with the same starting Gram agree by (G1).

At the Euler limit write $`u_*= (9U_*/2)^{1/3}`$, $`b_*=w_*=0`$. The linear angle velocity in (I3) vanishes. The two longitudinal eigenvalues on the right of (I2) are

```math
             2/9+4/9,\qquad 2/9+4\lambda/(9U_*).
```

Indeed differentiating a scalar force on a line gives twice the positive force matrix on longitudinal variations. On the transverse column the eigenvalue is
$`2/9-2\lambda/(9U_*)`$. The infinitesimal rotation of the first column is removed. Thus the longitudinal modes have one positive root each and decaying roots $`-1`$ and $`-\alpha`$ with $`\alpha>1`$. The transverse roots are

```math
                 -\delta,\quad -\delta_f,\qquad
                 \delta_f=(1+\sqrt{\Delta})/6 .
```

Here $`0<\delta\le1/6\le\delta_f<1/3`$ since $`\lambda>U_*`$. With $`y=(u-u_*,b,w,u',b',w')`$ the equation is $`y'=Ay+N(y)`$ with analytic $`N=O(|y|^2)`$. Every orbit converging to zero is $`O(e^{-\beta s})`$ for any $`0<\beta<\delta`$. This follows by the contraction proof with decaying and growing projections, allowing a polynomial prefactor in the exponential kernels in the repeated case. In particular $`\phi`$ converges by (I3).

For distinct roots choose $`\delta/2<\beta<\delta`$. Integration of the slow scalar mode with forcing $`O(e^{-2\beta s})`$ gives a coefficient $`a`$ with

```math
        (w,w')=a e^{-\delta s}(1,-\delta)+O(e^{-d s})
```

for some $`d>\delta`$. Here one takes $`d<\min(2\beta,\delta_f)`$ and uses variation of constants on the other modes. In the repeated case write $`\delta=1/6`$. The two constant-coefficient transverse solutions are $`e^{-\delta s}`$ and $`s e^{-\delta s}`$. Integration gives

```math
         w=e^{-\delta s}(as+b_0)+O(e^{-d s}),
                 \qquad \delta < d<2\beta,
 \tag{I4}
```

with the differentiated leading term and error of the same order for $`w'`$. Both longitudinal components and their derivatives are $`O(e^{-d s})`$ in this repeated case. Thus $`a`$ in these formulas is exactly (I1), and is nonnegative.

For distinct roots **matching the slow coefficient** implies a stronger bound than retaining just the displayed first asymptotic term. To see this take the difference $`D`$ of two reduced solutions with that same coefficient. Then
$`D'=AD+B(s)D`$, with $`B=O(e^{-\beta s})`$. The growing components and the $`-\delta`$ component can all be integrated backward from infinity. For the latter the vanishing slow coefficient imposes this choice. The kernel grows like $`e^{\delta(v-s)}`$ for $`v\ge s`$, but $`B(v)D(v)=O(e^{-2\beta v})`$. Integrate the remaining components forward from a fixed late $`s_0`$. On the space with weight $`e^{\beta s}`$ the integral operator has linear norm $`O(e^{-\beta s_0})`$, since $`2\beta>\delta`$ and the remaining decays are at least $`\delta_f`$. The same holds with weight $`e^{d s}`$ for any $`1/6<d<\delta_f`$. The forcing from the prescribed fast components at $`s_0`$ belongs to both spaces. Contraction and uniqueness prove $`D=O(e^{-d s})`$. The difference of the angles, aligned at infinity, has the same bound by (I3).

At a double root the difference for equal $`a`$ is $`O(e^{-s/6})`$ directly by (I4) and (I3). Hence in both cases two physical rays with the same $`a`$ satisfy $`\|X_1-X_2\|=O(\sqrt t)`$ after alignment. The mixing lemma proves uniqueness at every coefficient, including zero.

## Realizing each coefficient

We give the construction because convergence on compact time intervals alone need not preserve the desired asymptotic coefficient. First choose a solution $`R`$ on a late interval $`[t_0,\infty)`$ with the specified asymptotic data, and a symmetric $`P`$ satisfying

```math
    \dot R=RP,\qquad \dot P+P^2=-L(R),\qquad
      P(t)\succeq \frac1t\left(\frac12+\frac{q}{\log t}\right)\mathrm{Id}
 \tag{I5}
```

for some $`q>1/2`$ and $`t_0>1`$ sufficiently large.

For an equilateral limit take its parabolic homothety and $`P=2\mathrm{Id}/(3t)`$. For the Euler limit with $`a=0`$ use the Euler homothety itself. Take $`2/(3t)`$ in the occupied mode of $`P`$. In the unused mode take $`(2/3-\delta)/t`$ for distinct roots, and $`(1/2+1/\log t)/t`$ for the double root. Both solve the required scalar Riccati equation, the latter from the positive solution $`\sqrt t\log t`$ of the critical equation.

For an Euler limit with $`a>0`$ use the local stable manifold of (I2)–(I3). The coefficient of the slower eigenvector, or of $`s e^{-s/6}`$ in the double case, is a nonzero linear functional of the linear stable data, plus $`O(\|\xi\|^2)`$ for small stable parameter $`\xi`$. Indeed in the weighted contraction with $`2\beta>\delta`$ the solution has norm $`O(\|\xi\|)`$ and the correction to that coefficient is the integral of $`N`$ against at most $`C(1+s)e^{\delta s}`$. This gives small positive coefficients. Each lifts by (I3) to a genuine solution with positive transverse column on a late interval. Newtonian similarity $`R(t)\mapsto cR(t/c^{3/2})`$ multiplies the coefficient by $`c^{3\delta/2}`$, also for the logarithmic leading term. This realizes every positive $`a`$ on a late interval.

For that full-rank solution put $`P=R^{-1}\dot R`$ in the fixed plane. To check (I5), $`tP=2\mathrm{Id}/3+Z^{-1}Z'`$. In (I3), $`w'/w`$ is bounded and $`\phi'/w=(b'-bw'/w)/(u^2+b^2+w^2)`$ decays exponentially in $`s`$. Thus $`Z^{-1}Z'`$ differs from $`\mathop{\mathrm{diag}}\nolimits(0,w'/w)`$ by an exponentially decreasing matrix. In the distinct case $`w'/w\to-\delta`$ with $`\delta<1/6`$. In the double case $`w'/w=-1/6+1/s+O(s^{-2})`$. This proves (I5), for instance with $`q=3/4`$ at sufficiently large $`t_0`$.

For each $`T>t_0`$ minimize from the prescribed initial Gram matrix to that of $`R(T)`$, aligning $`X_T(T)=R(T)`$. A fixed finite-action connector on $`[0,t_0]`$ followed by $`R`$ gives the uniform bound

```math
 \mathcal A_{[0,t_0]}(X_T)+\mathcal A_{[t_0,T]}(X_T)
                             -\mathcal A_{[t_0,T]}(R)\le C_0 .
```

The actions on $`[0,t_0]`$ are uniformly bounded. One way to see this is to apply (G2) to the entire interval. It bounds $`E_T=\int_0^T(K-U)/T`$ in absolute value by $`\|R(T)-X_T(0)\|^2/(2T^2)+C T^{-2/3}=O(T^{-2/3})`$. Apply (G2) again to the prefix to bound $`\int_0^{t_0}U`$ and use the energy equation. In particular $`X_T(t_0)`$ stays bounded. The same argument gives compactness on every fixed initial interval.

The completed square on $`[t_0,T]`$ using (I5) therefore yields

```math
                      \int_{t_0}^T\|\dot X_T-X_T P\|^2\,dt\le C_1 .
```

Indeed the terminal Gram term vanishes and the one at $`t_0`$ is bounded. For any row the backward propagator of $`\dot x=xP`$ from $`v`$ to $`t`$, $`v\ge t\ge t_0`$, has norm at most

```math
              (t/v)^{1/2}(\log t/\log v)^q ,
```

by the differential inequality for its squared norm. With terminal difference zero, variation of constants and Cauchy–Schwarz give

```math
          \|X_T(t)-R(t)\|^2\le C_1\int_t^\infty
                 \frac{t}{v}\left(\frac{\log t}{\log v}\right)^{2q}dv
               =\frac{C_1 t\log t}{2q-1}.
 \tag{I6}
```

A subsequence converges on compact intervals to a minimizing ray, by the continuity proof of Theorem H. Its energy is zero by $`E_T\to0`$ and ordinary convergence on compact interior intervals. Bound (I6) passes to the limit for all late times. It forces the prescribed central limit and preserves $`a`$, since $`\sqrt{t\log t}=o(t^{2/3-\delta})`$ in the distinct case and $`o(\sqrt t\log t)`$ in the double case. The projected transverse length in (I1) has bounded derivative as a function of the matrix near the limiting shape, by homogeneity of degree one and a nonvanishing normalized first column. This proves existence without assuming that a limit of finite endpoint conditions automatically retains its behavior at infinity.

From zero, the two homotheties are already minimizing in the cases stated. For $`a>0`$ the ray cannot be collinear, and similarity accounts for all positive coefficients. In particular the exceptional shape ray cannot have zero coefficient even at the repeated root, by the mixing lemma with the Euler homothety.

## Topology of the set of initial velocities

For a fixed noncollinear placement the initial velocities of these rays form a compact set. Indeed $`K(0)=U(Q)`$ bounds them. On each finite prefix (G2) and energy bound the action. A subsequential uniform limit is minimizing by continuity of the fixed-duration value. It still starts at $`Q`$, so is full rank at every positive time and solves the ordinary initial-value problem with the limiting velocity. This last identification follows by continuous dependence on a short interval at the regular starting point. The limit has zero energy and zero angular momentum.

Near any ray with Euler limit the coefficient $`a`$ varies continuously **within this set**. We justify that late convergence is locally uniform in the required sense. In the reduced coordinates of (I2), choose a small closed ball about the Euler equilibrium inside the analytic chart and avoiding the other central shapes. For nearby initial velocities in the set, the reduced orbit eventually stays in this ball from a fixed large time onward. Otherwise there are initial velocities tending to the given one and corresponding first exits at $`s_j\to\infty`$, after a time when the limiting ray stays strictly inside. For zero energy $`v`$ increases and its final limit on every ray is at most $`\sqrt{2U_*}`$, since only one Euler ordering can pass and the equilateral value is smaller. Thus $`v`$ along the exit sequence tends to $`\sqrt{2U_*}`$, also at bounded time shifts, by comparison at each fixed late time on the limiting orbit. In a small neighborhood of an exit state $`d\tau/ds=\|Z\|^{-3/2}`$ is bounded and positive. A convergent subsequence of exit states gives a local solution with constant $`v`$, hence constant normalized shape and central configuration by $`v'=\|dY/d\tau\|^2/2`$ in $`\tau`$ time.

There is a radial time-translation mode to check in this argument. Since $`d(r^{3/2})/dt=3v/2`$, the same comparison at fixed late times shows directly that $`r(t_j)^{3/2}/t_j\to 3\sqrt{2U_*}/2`$ for $`t_j=e^{s_j}`$. In fact $`v`$ remains between its near-limit lower bound at a fixed late time and $`\sqrt{2U_*}`$ throughout the intervening interval. Thus the limit exit state has the equilibrium size and zero reduced derivative in (I2). It cannot belong to the boundary of the ball. This contradiction proves the uniform assertion.

Inside a sufficiently small such ball all future-bounded solutions lie on the local stable manifold. This follows from the forward version of the variation-of-constants contraction for the analytic velocity graph. The coefficient is continuous in the stable data by the integrable formula above, using the same starting time. Every sufficiently nearby ray consequently has Euler limit and nearby coefficient.

Conversely the initial velocity is continuous as a function of the coefficient on $`(0,\infty)`$. For coefficients in a compact interval inside this range use a single positive-coefficient reference solution and the similarity family in (I5). The shifts of log time are bounded. Thus $`q,t_0`$ and the constants in (I6) can be chosen uniformly. For the connector in the proof use (G2) with bounded endpoint sizes. Every subsequential limit at a positive coefficient still has that coefficient by (I6), hence is the unique corresponding velocity. At $`a\to\infty`$ the only possible limiting velocity is the equilateral one by continuity and local boundedness of the coefficient on the Euler part.

It remains to prove continuity of the inverse at $`a=0`$. We avoid any uniformity assumption in (I5) under unbounded shifts of log time at the repeated root. First the compact velocity set is **connected**. For each integer $`T\ge1`$, minimize from $`Q`$ in time $`T`$ to all Gram matrices with trace at most $`C_2 T^{4/3}`$. Their initial velocities form a compact connected set by Theorem G, continuity of the minimum and ordinary dependence on a short initial interval. For the latter, the energy is bounded by (G2) and the endpoint bound. Take $`C_2`$ so large that this set contains the initial velocities of all the zero-energy rays for every $`T`$. Such a common choice follows directly from (G2) since $`\int K=\int U\le C T^{1/3}`$ on each such ray. All velocities in the approximating sets have energies $`O(T^{-2/3})`$, by (G2). By the same prefix compactness argument every limit as $`T\to\infty`$ belongs to the zero-energy set. Thus the compact connected sets converge to that set in Hausdorff distance, proving connectedness. Equivalently a separation of the limit by disjoint open neighborhoods would eventually separate the approximants.

The cluster set of the initial velocity as $`a\downarrow0`$ is connected, being the intersection of the nested compact connected closures of the images of $`(0,\epsilon]`$. The only possible members are the zero-coefficient velocity and the equilateral-limit velocity. The first is not isolated in the full connected set, and by local continuity of the coefficient every sequence of other velocities tending to it has coefficients tending to zero. It therefore belongs to the cluster set, which must be a singleton. This proves continuity at zero. Compactness and bijectivity give the asserted closed interval, including both endpoints. $`\square`$
