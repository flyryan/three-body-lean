# Reconstruction with missing data

[Subject index](README.md#the-seven-pass-experiment-and-its-methods) · [Reader’s guide](../Measurements.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

Lean checks [all 91 choices of twelve readings](../ReadingTable.md) for the stored quadratic model. Applying the result to the physical motion still needs [derivative estimates](../ReadingTable.md#what-the-physical-problem-still-needs).

Suppose the only data are the time and minimum separation of each of seven labelled pair encounters. Neither the velocities nor the masses are supplied. This section gives a local uniqueness result and a correction algorithm for the spatial example. A time and a distance count as **two** readings. They are measured in fixed units from a known clock origin. We require the slots and pair labels to be known.

## Which quantities can the measurements determine?

Distances are unchanged by translations, boosts and constant orthogonal transformations. With $`G`$ given, 12 local degrees of freedom remain from 18 initial position and velocity coordinates and three masses. For unknown $`G`$, read the mass parameters as $`Gm_i`$ in the units where $`G=1`$. Distances alone cannot separate them. The following frame removes the ambiguities locally.

Use the seven-encounter benchmark, with bodies numbered 0, 1 and 2. Fix $`q_0=(1,3,0)`$ and $`v_0=(10^{-6},0,10^{-3})`$. Require the starting triangle to be in the plane $`z=0`$, with $`q_{1y}=-1`$ and $`q_{1x}`$ near $`-2`$. Use the side of the first edge containing the benchmark third vertex. Choose the normal for which $`(v_1-v_0)_z<0`$. These choices are possible and unique locally on congruence classes. In particular the first edge has length 5 at the center, its required vertical component in the plane is $`-4`$, and its horizontal component stays negative. The 12 unknowns are

```math
          q_{1x},q_{2x},q_{2y},\quad v_1,\ v_2,\quad m_0,m_1,m_2 .
```

Write $`x`$ for their displacements in this frame. Let $`F(x)`$ list the readings $`t_1,d_1,\ldots,t_7,d_7`$ in encounter order, with cutoff $`0.6`$ and horizon 12.

**Theorem (local reconstruction).** On $`\|x\|_\infty\le r=2^{-25}`$ every choice $`J`$ of 12 of the 14 readings satisfies

```math
 \|x-z\|_\infty \le 71000 \|F_J(x)-F_J(z)\|_\infty .                 \tag{OI1}
```

On the larger box of radius $`2^{-24}`$ the same assertion holds with 200000. The first six encounters alone give a bound of 1743 on the box of radius $`2^{-21}`$. The inverse near each interior point is real analytic. In particular the unknown masses and relative initial state are jointly identified in these neighborhoods. No genericity proviso on points inside the boxes is needed.

Two missing readings can occur anywhere, including the loss of a complete encounter. Alternatively a single reading can be arbitrarily corrupted with its location unknown. Indeed two candidate explanations must still agree on at least 12 readings. If every good observation is within $`\epsilon`$ of its true value, the maximum distance between compatible states in the smaller box is at most $`142000\epsilon`$. With exact data these conclusions are sharp in the number of slots. Eleven specified readings leave a curve of indistinguishable states near every interior point, by the inverse function theorem applied to any extension to twelve. Two such states agreeing on eleven entries can both be made consistent with the same report by changing at most two entries each.

For intuition, when both measurements at the specified encounter are missing the bounds in (OI1) at radius $`2^{-25}`$ can be replaced by the following upper bounds. The numbers are Lipschitz bounds in the stated units and frame.

| Missing encounter | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|:--|--:|--:|--:|--:|--:|--:|--:|
| Amplification | 1351 | 703 | 1142 | 1385 | 5610 | 10323 | 1279 |

## Checking all 91 choices

Use (RC1) restricted to the twelve coordinates. For each selection take the matrix $`A`$ of the twelve linear forms and the matrix $`Q`$ of the quadratic coefficients on the 78 monomials. Propose $`B`$ by approximately inverting $`A`$ with dyadic entries at 128 fractional bits. Every bound below is rechecked by integer products. For each row $`i`$ form

```math
 \begin{aligned}
 C_i&=\|(1-BA)_{i,*}\|_1+\sum_j|B_{ij}|e_{1,j},\\ L_i&=2\left(\|(BQ)_{i,*}\|_1+\sum_j|B_{ij}|e_{2,j}\right),\\ H_i&=\tfrac{27}{4}\sum_j |B_{ij}|K_{20,j}.
 \end{aligned}                                                     \tag{OI2}
```

Here $`1`$ is the identity matrix and $`e_{k,j}`$ bounds the coefficient-sum error of degree $`k`$ at reading $`j`$. For any unit direction $`v`$ in the maximum norm, and $`\|x\|_\infty\le r`$, use the circle $`x+\zeta v`$ with $`|\zeta|=r/2`$. The residual in (RC2) has modulus at most $`K_{20,j}(3r/2)^3`$ there when $`3r/2\le2^{-20}`$. Cauchy's derivative bound gives the factor $`27r^2/4`$. The derivative of each retained quadratic monomial has directional magnitude at most $`2r`$. Thus

```math
      \|1-B\,DF_J(x)\|_\infty
         \le q(r)=\max_i (C_i+L_i r+H_i r^2).                     \tag{OI3}
```

The estimate extends to zero by continuity. Premultiplication **before** taking absolute values in $`BQ`$ is helpful.

The exact checks (`verify_encounter_inverse.py`) give $`\|B\|_\infty<55005`$ for every selection. The largest $`q`$ is below $`0.22`$ at $`2^{-25}`$ and below $`0.75`$ at $`2^{-24}`$. For the first six encounters $`q<0.27`$ even at $`2^{-21}`$. Integrate (OI3) on a straight segment. This gives an inverse constant $`\|B\|_\infty/(1-q)`$, checked **per selection** for the bounds stated above. Both $`B`$ and $`DF_J`$ must be invertible. An explicit sufficient test for existence from twelve numbers $`y`$ is

```math
                  \|B(y-F_J(0))\|_\infty\le (1-q)r .
```

Then $`x\mapsto x+B(y-F_J(x))`$ is a contraction mapping the closed box into itself. Existence for an arbitrary longer list requires consistency of its additional readings.

There is a qualitative extension. On any connected open analytic continuation of the same fourteen functions in this gauge with simple labelled minima, every one of these minors is nonzero on a common open dense set of full measure. Each determinant is real analytic and nonzero at the benchmark. The identity principle and the measure-zero property of a nontrivial analytic zero set give the claim. This gives **local** recovery there. It neither bounds a neighborhood there nor identifies distant points.

## A correction procedure with one forward query per round

The inverse solver (`encounter_inverse.py`) accepts rational observations or enclosing intervals. Start with the allowed input box. In each iteration let $`a`$ be its rounded midpoint, $`d`$ an upper bound for $`\|a-x\|_\infty`$ in the box, and $`r`$ a bound for the norms of its points and $`a`$. Calculate the fourteen outputs at $`a`$ once. Use either the explicit table or a fresh preflight solve. For each set $`J`$ of twelve available readings form the box

```math
       a+B\bigl(Y_J-F_J(a)\bigr)
               +\prod_i[-d(C_i+L_i r+H_i r^2),\,d(C_i+L_i r+H_i r^2)]
                                                                    \tag{OI4}
```

where $`Y_J`$ are the reported intervals. Equation (OI3) in each row proves inclusion whenever those twelve readings are good.

With erasures, intersect the current box and all applicable (OI4). With one possible corruption try each index as the one to discard. Intersect all (OI4) avoiding it with the current box. Remove hypotheses with empty intersection and take the coordinate hull of the survivors. The true answer always survives for consistent data. Passing this necessary test by itself gives no existence assertion. In particular, clean data need not identify any unique bad index.

Any two surviving boxes use at least one common set $`J`$. Both lie inside that single (OI4), even if they derive from different excluded indices. With uniform measurement and forward-query half-widths $`\epsilon`$ and $`\eta`$, the resulting hull has maximum half-width at most

```math
              q d+\max_J\|B_J\|_\infty(\epsilon+\eta).
```

With exact arithmetic and exact measurements this gives geometric convergence even with an unknown bad entry. At fixed precision include the outward rounding of (OI4) and of the next midpoint. The implementation uses units $`2^{-224}`$ and charges the midpoint error by taking the larger half of each interval. For arbitrary accuracy one can increase this precision and the point calculation precision. For example, in the smaller box, with exact measurements and point error $`\le2^{-b-20}`$, $`b+1`$ rounds starting at the full radius suffice for absolute error $`2^{-b}`$ if box rounding and midpoint rounding cost at most $`2^{-b-5}`$ per round. This follows from $`q<0.22`$ and $`\|B\|_\infty<55005`$. The count is a conservative upper bound. The implementation permits choosing how many fast polynomial rounds to use before the more expensive point queries.

## Reconstruction trial

Offset coordinate $`i`$, starting at zero, by

```math
                  \frac{((73i+10)\bmod 129)-64}{2^{36}} .
```

Generate observations by a separately integrated mesh with 180 steps of width $`2/5`$, degree 100, at 440 bits. Isolate the events and round the observations outward to 86 fractional bits. The inverse receives only these intervals and the neighborhood specification. The test (`verify_encounter_inverse.py`) removes every possible pair of readings in turn. It also changes each single reading in turn by $`\pm10^{-5}`$, supplying no index to the correction routine. All cases must enclose the original input and the corrected outputs. Each single-error case must isolate the changed slot. Controls include clean data, two large errors, misuse of erasures, a permuted inverse matrix and checks at opposite corners of the smaller box.

The maximum recovered input widths were below $`2.66\,10^{-14}`$ for all 91 pairs of erasures and $`9.3\,10^{-16}`$ for all fourteen single changes. With the fourth time changed, two additional forward solves at 78 bits gave width below $`2.22\,10^{-21}`$ in every coordinate. The supplied time was approximately $`6.897708623`$ and the correct value approximately $`6.897698623`$.

The experiment uses synthetic intervals far narrower than most observational uncertainties. The theorem quantifies local sensitivity and the role of redundant readings in this idealized model. Measurements of closest approach are distinct from transit timings, which depend on a line of sight. Related work includes [Agol, Hernandez and Langford on differentiable orbital calculations](https://arxiv.org/abs/2106.02188) and [Hsiang and Straume on reconstruction from planar shape curves](https://arxiv.org/abs/1803.06866).
