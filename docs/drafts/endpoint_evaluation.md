# Evaluating at a possible final instant

[Subject index](README.md#earlier-lineups-and-exact-decisions) · [Reader’s guide](../ResearchMap.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

<details>
<summary>Definitions and results used below</summary>

* [M · Deciding eventual collapse](negative_decision.md)
* [N · Deciding collapse by a deadline](finite_clock.md)

</details>

Let $`S>0`$ be a query time. Assume only that $`S\le T`$ for the maximal binary-regularized orbit. If $`S=T`$ return the continuous triple endpoint. This problem differs from a promise that a collision **will** occur by a specified deadline.

**Theorem O.** Computing the positions at $`S`$ with just this promise is equivalent to one $`\mathrm{LPO}`$ question. Already with unit masses, $`G=1`$, $`E=J=0`$ and $`S=1`$, the position map is locally unbounded at the equilateral homothety ending at $`S`$. The nearby inputs exhibiting unboundedness may be chosen entirely collision-free through time 1. They are just as admissible under $`S\le T`$ as the reference collapse.

For the upper bound use the one semidecision $`T>S`$, tested by a finite regularized clock going strictly beyond $`S`$. With that bit the ordinary finite-prefix calculation suffices in the strict case. In the remaining case all three positions equal the known affine center. This argument also computes the position path on the whole closed interval. In the equality case the exact supplied upper bound gives the short terminal estimate of Theorem N.

## A branch with unbounded radial speed

Use the isosceles boundary equation (M4) at $`a=1`$. Start at $`\theta=-L`$ on the incoming Lagrange equilibrium, $`v=-\ell=-\sqrt6`$. Choose the unstable branch decreasing toward the negative base binary. In the unfolded coordinate this means beginning at $`-m`$ rather than $`-p`$. After the bounce the angle increases through $`-L`$ at $`m`$ and $`L`$ at $`p`$. The strict barrier calculation (`verify_spiral_return.py`) with 4096 intervals per piece $`[-m,0],[0,m],[m,p],[p,707/500]`$ proves

```math
 -1.639 < v(0)<-1.633,\qquad
 -0.343 < v(m)<-0.335,\qquad 1.543 < v(p)<1.549 .
```

Thus $`v<\ell`$ up to $`p`$, justifying the angular chart. By the 3977th interval on the last piece the lower barrier exceeds $`2.44969>\ell`$, with $`z<\sqrt2`$. A second mesh with 2048 cells per piece also passes. The threshold is crossed strictly in the **outer** sector $`L<\theta<\pi/2`$. If a turn occurred earlier on this final piece, then $`v^2=2V(\theta)>2V(L)`$ would already prove strict crossing.

Consequently the branch remains separated from $`L`$ on its subsequent tail, since $`v`$ increases and $`v^2\le2V`$. It must have $`v\to+\infty`$. Otherwise the binary-regularized boundary orbit stays in a compact set, where its limit set would lie in $`v_\sigma=0`$. This derivative is positive at a binary, and elsewhere vanishes only at $`u=0`$. Invariance would give a central shape in the outer sector, which does not exist.

Lift to a genuine zero-energy orbit by solving $`r'=rv`$ from a positive radius along this boundary solution. The shape and $`v`$ equations depend on energy only through $`hr`$, now zero. This orbit $`q(t)`$ in centered coordinates exists for all real physical time. In the past $`r\to\infty`$ along the incoming Lagrange limit. In the future the radius increases after the unique zero of $`v`$, excluding a finite triple endpoint. The finite-endpoint theorem supplies continuation through all finite physical times. To clarify the use of the limit set, on any tail with bounded $`v`$ the regularized shape variables and their derivatives remain bounded on the energy shell, including at the two binary endpoints. The clock to the future in the regularized parameter cannot stop at a finite value with bounded core and finite radius.

In physical time $`d(r^{3/2})/dt=3v/2`$ gives

```math
 \frac{r(t)^{3/2}}{|t|}\longrightarrow\frac32\ell\quad(t\to-\infty),
 \qquad
 \frac{r(t)^{3/2}}{t}\longrightarrow\infty\quad(t\to+\infty).
```

The first limit includes the usual incoming homothetic position and velocity asymptotics, since $`\theta\to-L`$ and $`u\to0`$. The second uses only monotonicity and divergence of $`v`$.

## Moving the near miss slightly earlier

Choose $`t_j\to\infty`$ at regular times with $`r_j=r(t_j)`$, and let $`D_j\to\infty`$ so slowly that $`\lambda_j=D_j/r_j\to0`$ and $`\Delta_j=t_j\lambda_j^{3/2}\to0`$. For example take $`D_j=(r_j^{3/2}/t_j)^{1/3}`$. The scaled motions

```math
          X_j(t)=\lambda_j q\left((t-1+\Delta_j)/\lambda_j^{3/2}\right)
```

have initial positions and velocities tending to the equilateral homothety collapsing at 1. They have $`E=J=0`$. At time 1 their mass radii are exactly $`D_j`$, tending to infinity. This proves the asserted unboundedness on regularized inputs. Merely shifting the near miss to the query time without the earlier offset would not produce this conclusion.

One can remove all the intermediary binaries from the approximants. Each fixed approximant has a compact regularized interval slightly beyond the query time, with ordinary endpoints. In a sufficiently small neighborhood of its data the positions at 1 vary continuously and there are only finitely many binary windows to consider. Each exact-binary locus in these windows is a hypersurface even at fixed energy and spin by the Levi-Civita section test of Theorem C1, transported back through the preceding regularized flow between ordinary sections. Their finite union cannot fill any neighborhood. Choose nearby data off that union with the same energy and zero spin, keeping the final mass radius above $`D_j/2`$ and perturbing the starting state by less than $`1/j`$.

For the effective reduction there is no need to compute the limits on the boundary orbit. The ordinary noncollinear initial chart at zero energy and spin has a computably dense parametrization. Take a nearby centered triangle and normalize a velocity in its linear zero-spin kernel to the radius $`\sqrt{2U}`$. Search over such computable points, with finite-prefix and positive-gap tests, for one within $`2^{-n-3}`$ of the reference state having mass radius above $`n+2`$ at 1. The preceding argument proves termination for every $`n`$. Return the reference state on the all-zero input stream and the $`n`$-th constructed state when the first one occurs at $`n`$. The geometric error allowance gives a name computable from the stream. The answer at 1 has mass radius zero or above 1, separated by a strict gap. This gives $`\mathrm{LPO}`$. $`\square`$

These statements use Newtonian point masses. The large separations result from very large outgoing speeds compensating a deeply bound pair. There is no general uniform modulus of precision for evaluation exactly at an unknown last instant. At every strictly earlier physical time the ordinary regularized computation still terminates.
