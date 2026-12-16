# Later collapses and accumulation of velocities

[Subject index](README.md#negative-energy-and-collapse-times) · [Reader’s guide](../NegativeEnergy.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

<details>
<summary>Definitions and results used below</summary>

* [N · Deciding collapse by a deadline](finite_clock.md)
* [P · Returns near collision with unequal masses](unequal_returns.md)
* [S1–S4 · Excluding an earlier lineup](shape_barrier.md)
* [S · Isolating possible launches](launch_atlas.md)
* [AP · Counting all launches by a deadline](prompt_collapse.md)
* [NC · An interval with exactly two direct launches](negative_count.md)

</details>

Fix $`G`$, the positive masses and a negative centered energy $`h=-H`$. Work first in the centered plane with the velocity of the center fixed separately. The noncollinear placement $`q`$ is ordinary. A spatial starting triangle has the same collapse problem in its own plane. All the counts below allow arbitrary prior alignments and analytically continued binary encounters. Set

```math
      P=\frac{\pi\kappa}{\sqrt2\,H^{3/2}},\quad
      C_B(q)=\{v:\ (q,v)\text{ first reaches total collision at }T\le B\}.
```

Write $`C_\infty(q)`$ for all finite-time collapses, and put $`C_b=\varnothing`$ for $`b\le0`$. For a set of velocities $`C`$ write $`C'`$ for its set of accumulation points. Iterate this operation with $`C^{(0)}=C`$. This counts layers of accumulation, allowing arbitrarily many distinct velocities in each layer.

**Theorem AQ.** The following statements hold.

1. For every noncollinear $`q`$, $`C_P(q)`$ has a finite description by computable analytic equalities and inequalities on compact rectangles, with computable analytic formulas there for the collapse times on the solution set. The representation is obtained without a real equality oracle. There are finitely many connected components. In particular a countably infinite set without a continuum is impossible by this deadline.
2. For almost every $`q`$, simultaneously for every finite $`B>0`$, $`C_B(q)`$ is compact, countable, and

```math
                          C_B(q)'\ \subseteq\ C_{B-P}(q).
                                                                  \tag{AQ1}
```

Thus $`C_{NP}^{(N)}=\varnothing`$ for positive integers $`N`$. By $`P`$ there are only finitely many answers. Through all time the answers at these placements are at most countably infinite, and there is an ordinary algorithm to enumerate them, with a computable name for each velocity, time and history. The generic set is also residual, meaning it contains a countable intersection of open dense sets.
3. At $`P`$ the finite count and isolating boxes are computable with a termination guarantee on an **open dense full-measure** set. At arbitrary placements three successive finite batches of real zero tests suffice to determine the finite count or report a continuum, with a description by analytic cells.
4. The bound on layers is sharp. For each $`N`$ there are open ranges of strictly unequal masses and scalene placements where $`C_{NP}^{(N-1)}\ne\varnothing`$, already using only binary-free motions in the construction. In particular at generic placements in these ranges the first empty layer is exactly $`N`$. There are also fixed strictly unequal masses and open sets of placements for which, at generic placements, the all-future count is infinite and **every** collapsing velocity is approached by others with arbitrarily late collision times.

No restriction to the first noncollinear segment occurs in (AQ1). The possible loss of a whole period is what allows a compact velocity fiber of countably infinite size at a finite deadline.

## Keep the clock with the state

Consider the set of triples $`(q,v,T)`$ for actual collapses of energy $`h`$, with $`T`$ the first total-collision time. This is an embedded four-dimensional real analytic manifold. We give the local argument, since omitting the last coordinate prematurely would cause a difficulty.

Take a late ordinary point at a fixed positive physical time $`t_0`$ on a given collapse, with $`R=\sqrt I`$ small and decreasing. A noncollinear trajectory approaches a Lagrange shape and stays noncollinear on its last open segment. The normalized $`d`$ of (S1) tends to $`\kappa`$. Take the point sufficiently late that $`x=HR/\kappa<1/4`$ and $`d<\kappa+\delta`$ with strict shell margin in (S3). For every nearby collapse with duration close to the given $`T`$, the same section is reached, and the remaining motion cannot increase in size. Indeed choose

```math
           T-t_0 < P-(\kappa/H^{3/2}) F_1(x)
```

strictly, possible as $`R\to0`$, and use (AP4). On the final nonincreasing arc, $`d`$ decreases to $`\kappa`$. The full factor in (S1) in absolute value includes $`\sqrt{1-HR/d}\ge\sqrt{3/4}`$. Thus the small-$`d`$ test prevents any line-up in the remainder. In fact its duration in dimensionless time is at most $`F_1(x)`$ from the speed bound $`D\ge1`$ in (AP3). It is the unique short direct solution by (NC1)–(NC2).

The chart (S9) allows small negative values of its energy parameter $`k`$. The contraction, complex derivative bounds and clock integral there apply unchanged. By taking the starting point of this chart sufficiently close to total collision we obtain the short solution. The two section equations (S10) are then necessary and sufficient locally, with the time given by $`t_0`$ plus the analytic tail time. To see the submersion property, use the fixed-energy, zero-spin phase manifold near the section. The radial velocity is nonzero, so the placement and the two components of horizontal shape speed are independent coordinates. The two equations solve for these speed components. Transport back to the original ordinary point is locally an analytic diffeomorphism. Earlier isolated binaries are crossed in regularized time and the elapsed clock is inverted only at an ordinary endpoint. This gives dimension $`6-2=4`$. The physical time $`T`$ has nonzero differential on this manifold, since advancing the initial state slightly along its ordinary trajectory subtracts precisely the elapsed time.

When $`T\le P`$, the same proof with
$`t_0>(\kappa/H^{3/2})F_1(x)`$ controls **all** nearby collapses by $`P`$, without any lower bound on their remaining times. Every collapse by $`P`$ admits such a chart. The set in $`(q,v)`$ so obtained is locally the two-equation graph restricted by an analytic deadline inequality. The projection to placement is proper. Velocities are bounded on compact sets of ordinary placements by the energy. At a limiting state surviving past $`P`$, survival to a slightly later ordinary time is open, excluding the limit. At a limit with earlier first collision the durations converge to that first time by Theorem N, since a distinct limit would exceed $`P`$. This proves the compactness assertion for the clock graph through $`P`$. For $`C_B`$ at any finite $`B`$ the argument by survival alone gives compactness after the clock is dropped.

## Simultaneous genericity at every duration

Apply Sard's theorem to the projection of the four-dimensional manifold to placement. Its critical set is exhausted by compact subsets, so its image is contained in a countable union of closed sets of measure zero. On the complement every triple is a local analytic graph over placement. There are at most countably many in each fiber, by second countability. For spatial inputs use local orthonormal frames of the initial plane. The same conclusion holds in independent side lengths by local product coordinates and rotational invariance.

At such a placement take distinct $`v_i\in C_B(q)`$ converging to $`v`$. Pass to a subsequence with $`T_i\to S\le B`$. The limit launches a total collision at $`T\le S`$ by ordinary survival. If $`T=S`$, the local inverse at $`(q,v,T)`$ contradicts the distinctness. Otherwise Theorem N gives $`S\ge T+P`$. This proves (AQ1) and the iterated assertion. A compact set with no accumulation points is finite.

At $`P`$ additionally remove the image of the three-dimensional section $`T=P`$. This image has measure zero. By compactness through this deadline, its union with the critical images for $`T\le P`$ is relatively closed. At every remaining placement there are finitely many strictly earlier solutions, all transverse, and there are no others on a neighborhood except their analytic continuations. This proves the claimed open full-measure result.

## Producing the description

Parameterize the centered zero-spin velocities at $`q`$ in an orthonormal frame for the three-dimensional linear kernel of angular momentum. In these coordinates the energy sphere has radius $`\sqrt{2(U_0-H)}`$. Use the six faces of the unit cube, normalized radially, each parameterized on a closed square. Multiplication by $`\sqrt{2\max(U_0-H,0)}`$ is computable. Impose $`U_0-H\ge0`$ as a separate scalar inequality, and identify equal outputs. At zero radius there is only the candidate zero velocity. If $`U_0<H`$ the positive-part convention still gives an ordinary state on which one can do a finite transport. In the cover search one may also discard all data as soon as $`U_0<H`$ is detected. At equality continuity of initialization suffices, with analytic dependence on the two face variables.

On each face subdivide using the following open tests, enumerating times, chart sizes and precisions together.

* Strict survival to some ordinary time past $`P`$ excludes collapse by the deadline.
* The late ordinary section with the strict inequalities above yields analytic equations and an analytic time function, with the added inequality $`T\le P`$.

The tests cover every point. They have effective interval certificates on smaller rectangles by the analytic constructions of (S9)–(S10). Nonidentity of a binary clock rate in between is never needed as a test. A finite subdivision is found by compactness. This proves the representation result, also for real inputs supplied by certified approximations. Real analytic functions on neighborhoods of these compact rectangles admit the finite decomposition described below.

At regular placements avoiding the boundary, search for strict inverse tests and strict exclusions as in Theorem S. The exclusions include $`T>P`$ where a matching graph has already been constructed. To use a single planar chart for counting, one can search over stereographic poles until a neighborhood of one pole is excluded, then use a sufficiently large compact square covering the rest. This succeeds for a finite set. The open full-measure assertion can discard the hypersurface $`U_0=H`$. To enumerate transverse solutions without a deadline, run all local inverse searches together. Require a finite ordinary transport and matching into (S9) with the incoming sign, together with a time interval of width less than $`P/3`$. A zero always gives a real collapse. Conversely the local graph in the space with time proves that every transverse collapse is found. Duplicates can be suppressed. Different certified points separate by refinement, and identical ones eventually lie inside each other's open uniqueness neighborhoods in the variables including time. If the total count is unknown the enumeration supplies no last-answer signal.

Here are details for the general count by $`P`$. They allow the possibility that a projection loses rank.

1. In one finite batch test the empty and zero-radius cases and, on all rectangles, which equation or inequality functions vanish identically. An analytic function on a connected open rectangle is nonzero somewhere exactly when this can be witnessed by a strict test on a rational point. One $`\mathrm{LPO}`$ question suffices per identity. For a singleton velocity its membership is determined by its chart using scalar zero tests and then signs.
2. For the remaining functions take local rational linear coordinates such that no retained function vanishes identically on the vertical line through the point in question. This is possible by their first nonzero homogeneous Taylor terms. Include all linear boundary functions of the original rectangle. By the contour search of Theorem S each such function has a polynomial describing its zeros in a small box, with analytic computable coefficients in the first variable. Use rational rotated rectangles contained in the complex extension domain. To avoid obstructions from roots just beyond a box, keep **all** the roots in each contour disk and include the horizontal edges as additional factors. Take a finite covering. For instance choose one-sided strict or weak inequalities to assign each original face edge and each overlap to just one box. The linear conditions for all these choices can be included after the cover is chosen. A vertical boundary only adds a cut in the first variable. Multiply the polynomials on each box. The second batch determines the nonidentically vanishing moment determinants (S11) of these products.
3. Make the cuts and third-batch root tests of Theorem S. Include tests of every factor at all real section samples and of the original functions for signs on the resulting cells, using one point per cell. To prepare these before knowing coincidences, use every sorted real-part candidate at each tentative cut and midpoint, as well as midpoints of all pairs of the candidates and horizontal edges. Clip evaluation points to the box. Discard irrelevant candidates after the answers. The ordering of distinct real roots is fixed between cuts. Membership of a separated root branch in any one polynomial factor is locally constant by the winding counts on a small enclosing circle, hence constant on that interval. On a branch where an analytic factor has no zero its sign is constant, and on each complementary sector all retained functions keep their signs. Vertical fibers at the cuts are handled by their own samples. The zero-dimensional cells are individual points. Any retained open arc or region gives a continuum for positive kinetic radius. Boundary assignments prevent duplicate counts.

This finite cell construction also proves the asserted finiteness of connected components. It gives an upper bound on exact questions. A lower bound of one such question for the count follows already from Theorem AP, by varying a computable negative energy up to the computable merger value from below using a binary stream. For the nondegenerate S example the kinetic radius stays positive and the chosen energies remain in $`x_0>1`$.

## Why the layers can all occur

Use the crossing lemma of Theorem P. A transverse binary-free collapse at time $`T`$ is a limit of distinct transverse binary-free collapses with times tending to $`T+P_E`$, where $`P_E=\pi U_*/(\sqrt2\,H^{3/2})`$ for the selected Euler ordering. Each new crossing admits the same operation. Inductively, if $`T+jP_E<B`$, the velocity lies in $`C_B^{(j)}`$. The inequality has slack at every generation. The small-mass range in Theorem P gives $`(N-1)P_E<NP`$, and the starting transverse collapse can have time as small as required by choosing the initial placement close to a sufficiently small equilateral triangle. The strict tests persist under changes of masses and starting placement. The generic conclusion follows by intersecting with the regular set above.

For the unbounded-time assertion take a fixed mass triple from the split neighborhood in Theorem P. Reflection gives the lemma at either Lagrange orientation. At an arbitrary transverse collapse, including one with earlier binaries, pull a small velocity disk forward to its **last** ordinary incoming neighborhood. The transport between ordinary endpoints is analytic and invertible even with those earlier binaries, and the disk is transverse by the local rank test. Apply the return lemma from that point. This proves accumulation by later collapses at every regular velocity in the fiber. By repeating inside an arbitrary neighborhood, each time adding at least $`P_E/2`$, one gets arbitrarily late times there. A small open range of scalene placements has at least one collapse by the first transverse crossing. On its generic subset the all-future count is therefore countably infinite, with no isolated member. Its closure is perfect, so uncountably many velocities in that closure survive for all positive time. $`\square`$
