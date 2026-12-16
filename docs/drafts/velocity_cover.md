# Three reported collapse launches

[Subject index](README.md#the-seven-pass-experiment-and-its-methods) · [Reader’s guide](../StartingData.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

The three displayed rows are rounded. [Lean rules out an exact collision for each rounded row](../StartingData.md) and proves a unique direct launch. The count with earlier lineups remains a draft.

<details>
<summary>Definitions and results used below</summary>

* [J · Counting launches at nonnegative energy](all_collapses.md)
* [K · How the number of launches changes](collapse_count.md)
* [S1–S4 · Excluding an earlier lineup](shape_barrier.md)
* [S5–S8 · Starting at a triple collision](ejection_chart.md)

</details>

Here is a fixed positive-energy example with three different masses. Set

```math
 \begin{split}
  (m_0,m_1,m_2)&=(1,101/100,51/50),\qquad G=h=1,\\ (q_0,q_1,q_2)&=((0,0),(1,0),(49/100,1/20)).
 \end{split}
```

Prescribe zero center velocity. The energy is measured in the center frame.

**Result.** Exactly three velocities lead to total collision. Two of the paths have an earlier ordinary line-up, at very different times. None has a binary encounter. The three velocities are regular points of the placement projection. The count persists in an open neighborhood of these data. The statement applies also when the triangle is embedded in three-dimensional space.

The entries below are rounded. Each row gives the velocity of each labelled body at the initial instant. Use the enclosures (`collapse_launches.json`) and their defining contraction to specify the actual launches. Substituting rounded entries need not give a collision.

| Motion | $`v_0`$ | $`v_1`$ | $`v_2`$ |
|:--|--:|--:|--:|
| Direct | $`(2.414981,-0.188335)`$ | $`(-2.467809,-0.171635)`$ | $`(0.075986,0.354594)`$ |
| Early line-up | $`(2.389388,0.268599)`$ | $`(-2.446323,0.263412)`$ | $`(0.079802,-0.524162)`$ |
| Late line-up | $`(2.432320,-0.026756)`$ | $`(-2.488950,-0.017539)`$ | $`(0.079921,0.043598)`$ |

| Motion | Time to line-up | Time to total collision |
|:--|--:|--:|
| Direct | none | 0.145174859351 |
| Early line-up | 0.060806728349 | 0.143385300372 |
| Late line-up | 0.140209828626 | 0.141105080419 |

The time and all velocity entries are enclosed to widths less than $`10^{-28}`$ before reporting. The shooting test (`verify_pole_shooting.py`) gives the three existence proofs by (S5)–(S8), checks the line-up counts and compares a second choice of chart truncation and integration. In addition the physical all-pairs solver checks fifteen gap intervals on each orbit, and the fixed-duration action calculation checks the direct result. These comparisons test readout and propagation. To exclude every further solution we give an independent covering argument in the two actual angular velocity variables.

## Why the search is bounded and stays away from binaries

Use the ejection direction for notation. Recall (S1), $`S=(n,a)`$ and $`W=dS/d\tau`$ of (S5), and write $`W_*`$ for the sum of the three mass products $`w_i`$. The clearance calculation (`velocity_clearance.py`) uses only scalar inequalities in shape. It gives

```math
        V_{\rm end}<3.616,\qquad d_{\rm first\ line}>3.49,\qquad
        \sqrt{2\mu_i}\,|q_j-q_k|/r>0.60
                      \quad(i=jk)                              \tag{S12}
```

on any solution, where the second bound applies if a line-up occurs and the third applies throughout. Here $`\mu_i=m_jm_k/(m_j+m_k)`$. We derive the bounds so the exclusion of earlier binaries does not rely on the smoothness of the subsequent numerical steps.

For the first line-up estimate use an auxiliary unit-mass metric on the same triangle. Denote its size, height and potential by $`r_e,a_e,V_e`$. The normalized squared distances $`u_i=|q_j-q_k|^2/r_e^2`$ sum to three. Put $`\rho=\sqrt{1-a_e^2}`$. The three $`u_i-1`$ are the projections of a vector of length $`\rho`$ onto the three directions $`120`$ degrees apart as in Theorem K. Put

```math
 D=\sum_i w_i u_i/W_*,\qquad
 \delta^2=\tfrac12\sum_{i < j}(w_i-w_j)^2,\qquad
 \psi(x)=x^{-1/2}-1+(x-1)/2.
```

Then $`|D-1|\le \rho\delta/W_*<0.01`$ and $`0\le\psi(D)\le(D-1)^2`$ by Taylor's formula. The mass metric gives $`r/r_e=\sqrt{W_*D/M}`$ with $`M=\sum m_j`$. Hence

```math
 \begin{split}
 V-\kappa&=\sqrt{W_*D/M}
        \left(\sum w_i\psi(u_i)-W_*\psi(D)\right)\\ &\ge\sqrt{(W_*-\rho\delta)/M}\,
       \max\left(0,\min_i w_i\,(V_e-3)-\rho^2\delta^2/W_*\right),\\ V_e&\ge (1+\rho)^{-1/2}+2(1-\rho/2)^{-1/2}.
 \end{split}                                                      \tag{S13}
```

The last inequality is the equal-mass angular minimum of Theorem K.

Put $`x=\tan(\theta/2)`$ where $`\theta`$ is the equal-mass angular distance on the unit shape sphere from the starting pole. Up to first alignment, $`\rho=2x/(1+x^2)`$, $`|a_e|=(1-x^2)/(1+x^2)`$. Actual shape length dominates $`|dx|/(\sqrt{1.02}(1+x^2))`$. Indeed the mass norm of displacement before minimizing over translation, rotation and dilation dominates the equal-mass norm, while the normalization size grows by at most $`\sqrt{1.02}`$. Apply the scalar step of Theorem K on 1000 equal bands from zero to one. Use the left value of $`\rho`$ in the increasing lower bound for $`V_e`$ and the right value in all losses. This gives $`d>3.49264`$ at first alignment. For intermediate exclusions the same table applies on any prefix even after alignment. Reaching a given absolute height entails having passed every level between that height and the pole. We have

```math
        |a_e|=|a|\,\frac{r^2/r_e^2}{\sqrt{3m_0m_1m_2/M}}
                  \le 1.02 |a|
```

by the Jacobi determinant. Round the upper bound for $`|a|`$ up to the next multiple of $`1/128`$ and take the best lower bound for $`d`$ at a guaranteed preceding level.

For a selected pair denote its masses by $`A,B`$, the third mass by $`C`$, and the inner and outer reduced masses by $`\mu,\nu`$. Write $`s=\sqrt{2\mu}\,|q_j-q_k|/r`$. It starts above $`0.99`$ at the equilateral shape and ends above $`0.60`$. The lower bound

```math
  V\ \ge\ f(s)=\frac{AB\sqrt{2\mu}}s+
             \frac{((A+B)C)^{3/2}}{\sqrt{M-(A+B)s^2/2}}
```

follows from Jensen on the two remaining distances. It decreases up to the equilateral value by differentiation. Shape length is at least $`|ds|/\sqrt{2-s^2}`$. Apply the same scalar step on bands of width $`0.001`$ down to $`0.30`$. Then add the cost of recovery to $`0.60`$ in $`\sqrt d`$ using $`\sqrt{\max(0,f(s)-3.616)}`$ times half the length. The three lower bounds for the recovered $`\sqrt d`$ exceed $`1.95`$, impossible since $`\sqrt{3.616}<1.902`$.

For a minimum in $`[0.30,0.60]`$ apply (K3), which holds with this Jacobi normalization. Set $`L=s(2-s^2)/(8(1-s^2))`$. The inner term in $`V+2L V_s`$ is $`AB\sqrt{2\mu}(1-2L/s)/s`$. The other squared distances divided by $`r^2`$ are

```math
       R=A_0+c\,\sqrt{s^2(2-s^2)/(\mu\nu)}\,\cos\varphi,\qquad
       A_0=\frac{2-s^2}{2\nu}+\frac{c^2s^2}{2\mu},
```

with $`c=B/(A+B),-A/(A+B)`$ respectively. Each contribution per unit mass product is

```math
               \tfrac34 R^{-1/2}+(A_0/4-L A_0')R^{-3/2}.
```

The coefficient in parentheses is checked positive on each band. Convexity in $`\cos\varphi`$ puts the maximum of the sum at one of the two endpoints. On every band of width $`0.001`$ this upper bound is below the lower bound on $`d`$ already attained at its larger endpoint. The smallest verified margins exceed $`0.057,0.093,0.073`$ in cyclic pair order. This proves (S12). In particular all denominators before the inverse square root, namely $`1+\beta_i\cdot(n-p)`$ are larger than $`7/20`$ by the conversion in the verifier. The factors here are the squared gaps divided by $`r^2\ell^2`$.

## A comparison that distinguishes neighboring velocities

Take $`P=W_{12}-n W_3/a`$ on either hemisphere. A reflection takes both $`a`$ and $`W_3`$ to their negatives. At a direct point rescale to unit radius and let $`M_k(n)`$ be the minimum of $`\mathcal A_k`$ from zero to this Gram matrix, with $`k=hr`$ the energy after rescaling. The endpoint formula gives $`4\nabla M_k=P`$. Indeed $`W\cdot dS/4=P\cdot dn/4`$ in the horizontal metric. At fixed $`k\ge0`$ we have

```math
 \begin{gathered}
    M_k\ge 2\sqrt{2\kappa},\qquad
    |P|^2\le8(V-\kappa)/a^2,\qquad
    (n-p)\cdot P\ge0,\\ (n-\tilde n)\cdot(P-\tilde P+C_0(n-\tilde n))\ge0,\qquad
      C_0=\frac{3(V_{\max}-\kappa)}{a_{\min}^2\sqrt{2\kappa}} .
 \end{gathered}                                                     \tag{S14}
```

The last inequality compares two direct points on the same scaled energy section. Take an upper bound for their two potentials and a positive lower bound on their absolute heights. These bounds persist on the straight disk chord by convexity of $`V`$ and concavity of $`1-|n|^2`$. The first inequality is the scalar action bound, and the second uses $`d=V-|W|^2/8\ge\kappa`$ and the metric. The equilateral motion minimizes among all shapes at unit size by the same radial comparison. Convexity of $`M_k^4`$ from G.1 gives the third inequality and

```math
                 D^2(4M_k)\succeq -12\,\nabla M_k\nabla M_k^t/M_k
                          \succeq-C_0\,\mathrm{Id}.
```

Integrating along the chord proves (S14).

Write $`(P_2^*,P_3^*)=(W_2,W_3)`$ for the two free **sphere** components at the given triangle, with the orientation of the actual placement. Then $`W_1=-(n_2W_2+aW_3)/n_1`$, since $`n_1>0`$. The radial sign of any ejection is positive. A further velocity must have passed a line-up, by uniqueness of the direct solution. Thus by (S12)

```math
      |W|^2<8(3.616-3.49)<(11/8)^2.
```

Cover the square of half-width $`11/8`$ in these two coordinates. Move **back** towards collision with independent variable $`\xi=\log(r_{\rm end}/r)`$. At each $`\xi`$, $`r`$ and $`k`$ are common to the whole square. If $`d<3.49`$ for a possible solution, the remaining motion towards collision is direct by (S12). We may reject any rectangle violating (S14). The comparison may use either of the known indirect solutions transported to the same section after both have passed this test.

To prove uniqueness on an entire rectangle containing a known zero, let $`N`$ and $`Z`$ be the two by two derivatives of $`n`$ and $`P+C_0 n`$ on the transported rectangle. Here $`C_0`$ is **constant**, chosen for the whole rectangle. Enclose the derivatives in intervals, with positive rescalings of their two columns common to both matrices. Require the symmetric part of $`N^t Z`$ to be negative definite for all entries in these intervals. For two possible solutions in the rectangle the two endpoint differences are mean derivatives applied to the parameter difference. Both mean matrices lie in the checked intervals. Their strictly negative pairing on a nonzero difference contradicts (S14). The same differential argument shows regularity. A nonzero parameter variation tangent to the direct graph would violate its differential lower bound. The direct solution itself is regular by the local graph theorem. Persistence now follows by properness in Theorem J.

## The interval cover

The cover code (`velocity_cover.cpp`) uses (S5) in reverse with $`u=(2(d+k))^{-1/2}`$, $`D_i=(1+\beta_i\cdot(n-p))^{-1/2}`$ and the eight evolving variables

```math
 \begin{split}
     S_\xi&=-u W,\qquad
     W_\xi=u\big[(n\cdot g+|W|^2)S-(g,0)\big]+W/2,\\ d_\xi&=-|W|^2/8,\qquad k_\xi=-k .
 \end{split}
```

The two derivative columns evolve by the product rule, with the derivative of $`v^{-1/2}`$ given by $`-v^{-3/2}/2`$. For time coefficients of $`z=v^{-1/2}`$ use $`2v z'+v'z=0`$. Evaluate the degree $`N-1`$ interval Taylor polynomial on the whole unit step fraction and widen by $`2^{-13}`$ in each entry. Starting anew on this proposed tube bound the coefficient of order $`N`$ with the very same recurrence. It bounds the Taylor remainder on the step if its magnitude is strictly below the widening. Indeed a first exit would violate Taylor's formula on the prefix to that exit. All denominators must pass strict tests. At each endpoint intersect the value enclosure with the separately transported midpoint plus the scaled derivative bounds times the half-widths. Powers of two rescale both sensitivity columns independently to retain precision.

All accepted bounds use directed integer arithmetic with 54 fractional bits. The guard is $`2^{60}`$ in integer units, with 128-bit products. The proposed square-root integer is adjusted in both directions by exact squaring. A guard failure or a failed comparison gives no exclusion. Subdivide in the parameter of larger estimated influence, rounding the two child radii **up**. A failed leaf at the maximum depth invalidates the entire certificate. Two disjoint local rectangles about the indirect roots have half-widths $`(2^{-12},2^{-10})`$ and $`(2^{-23},2^{-21})`$ respectively. Both pass the derivative test, at $`\xi=40/16`$ and $`73/16`$. The enclosure from (S8) is strictly inside the respective rectangle.

The other accepted leaves have one of the following proofs. They violate $`d\ge\kappa`$, or the sharper table in absolute height, or the normalized gap floor. They keep positive area back to $`d<3.49`$ and so could only give the known direct solution. They violate one of the two comparison tests in (S14). Finally some leaves are contained in the two local rectangles already proved unique. In particular the proof never excludes a launch merely because the integration has run a long time.

| Order | Step in $`\xi`$ | Rectangles tested | Step attempts | Final leaves | Unresolved |
|--:|--:|--:|--:|--:|--:|
| 11 | $`1/16`$ | 82,204 | 6,547,214 | 41,113 | 0 |
| 14 | $`1/8`$ | 115,114 | 4,537,241 | 57,568 | 0 |

The verifier (`verify_velocity_cover.py`) recomputes the existence proofs, the clearance inequalities and both covers. It also compares 2,448 component enclosures with an integration of the twelve-variable system and its derivatives, and requires bad root boxes to fail. The leaf totals (`velocity_cover_checks.json`) distinguish excessive-range attempts that led to subdivision from unresolved final leaves. Both grids use the same implementation. The proof rests on the inclusions and the coverage, independently of agreement between the grids.
