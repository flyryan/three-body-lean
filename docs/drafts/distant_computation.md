# Computing a launch for a distant target

[Subject index](README.md#escape-and-long-term-predictions) · [Reader’s guide](../Prediction.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

<details>
<summary>Definitions and results used below</summary>

* [M1 · The action gap for two equal limiting velocities](mixed_escape.md#coordinates-and-an-inequality-valid-on-every-finite-prefix)
* [W · Sending a target to infinity](distant_targets.md)
* [NC · An interval with exactly two direct launches](negative_count.md)

</details>

Take a target whose size diverges while bodies 0 and 1 have **ordinary** limiting separation $`D<\infty`$ and limiting terminal cosine $`c_b`$. Even at $`D=0`$, where the choice of $`c_b`$ is immaterial, the selected orbit separates this pair to infinity. Theorem W concerns a limit of finite endpoint problems. It does not assert that the limiting orbit keeps a bounded pair.

We use the ordinary Jacobi columns $`x,y`$ and the notation of (M1), with reduced masses $`\mu,\nu`$, $`z=t^{-1/3}`$ and $`s=\log t`$. Time starts at 1. Set $`c=\cos\theta_\infty\in(-1,1)`$ for an auxiliary ray and

```math
 M(c)=\ell_\infty/\sqrt{1-c^2},\quad
 \Lambda=\mu\sqrt{2G(m_0+m_1)D},\quad
 F(c)=\frac\Lambda2\left(\sqrt{\frac{1-c_b}{1-c}}
                              -\sqrt{\frac{1+c_b}{1+c}}\right).
```

The signed momentum is $`\ell=\mu\det(x,\dot x)`$ in the orientation making the angle from $`y`$ to $`x`$ positive. In these coordinates (W5) is $`M(c)=F(c)`$. By (W8) $`M`$ is strictly decreasing. Also $`F'\ge\Lambda/8`$ by the displayed formula. We use an action error to bound $`M`$ and then a flux estimate to recover a velocity error. All inequalities below concern infinite-time solutions.

## Recovering angular momentum from a finite test

Let $`P`$ be the unperturbed action gap bound in (M1) for the auxiliary ray. For the **actual** $`Z=(x/t^{2/3},y/t)`$,

```math
             \int_0^\infty \mathop{\mathrm{tr}}\nolimits(J\mathcal C^{-1}J^t)\,ds
                  \le 2P,\qquad J=Z'-ZK\mathcal C .               \tag{W9}
```

Indeed the completed square for the true minimizer to the finite prescribed end pays at most the trial gap, since the other remainder is nonnegative. The inequality passes to every compact interval by convergence to the ray, and then to infinity. Here $`K`$ is the **test** momentum correction.

Choose a small rational $`z_a`$ with the band $`[z_a/2,z_a]`$ inside the finite mesh. Bound $`|p|,|q|,z^2|r|`$ for the three entries of $`K`$ by $`B`$ on $`0<z\le z_a`$. The polynomial coefficient norms and analytic formulas for the tail supply this bound. Put $`A=\max(\mu^{-1},\nu^{-1})`$, $`g=6ABz_a`$ and require $`g<1`$. Then

```math
      \sup_{z\le z_a}\|Z-Z_\infty\|
       \le \rho=\frac{g(\beta+v)+\sqrt{6APz_a}}{1-g}.             \tag{W10}
```

Indeed $`\int\|K\mathcal C\|\,ds\le g`$ since $`\int z\,ds=3z_a`$ on the tail. The integrated norm of $`J`$ is bounded by $`\sqrt{6APz_a}`$ by (W9). Integrate from infinity where $`\|Z_\infty\|\le\beta+v`$ and absorb $`g`$ times the supremum. Thus $`\det Z`$ differs from $`-\beta v\sqrt{1-c^2}`$ by at most $`(\beta+v+\rho)\rho`$.

At some time in the indicated band, of $`s`$ length $`3\log 2>1`$, the first column of $`J`$ satisfies $`\mu |J_1|^2/z\le2P`$. Since $`\ell=q\det Z+(\mu/z)\det(Z_1,J_1)`$,

```math
        |\ell-q\det Z|\le(\beta+\rho)\sqrt{4\mu P/z_a}.
```

The change of $`\ell`$ thereafter is at most

```math
     \frac{3\mu Gm_2(\beta+\rho)^2 z_a^2}
             {(v-\rho-(\beta+\rho)z_a)^3}                          \tag{W11}
```

if the denominator is positive. The derivative of $`u/|u|^3`$ has operator norm $`2/|u|^3`$. Apply it along the segment between the two outer gaps, whose distance to zero is at least $`t[v-\rho-(\beta+\rho)z_a]`$, and integrate the resulting torque bound. These estimates enclose $`M(c)`$ directly from the trial polynomials.

## From a scalar error to a vector error

If $`|M(c)-F(c)|\le\epsilon`$ and $`c_*`$ is the desired root, monotonicity gives $`|M(c)-M(c_*)|\le\epsilon`$ and $`|c-c_*|\le\delta`$, with $`\delta=\min(2,8\epsilon/\Lambda)`$ when $`\Lambda>0`$. Any strict sign brackets can improve $`\delta`$. At zero separation use two such brackets or just $`\delta=2`$.

Return to mass-orthonormal columns for this estimate. Put $`N=\mathop{\mathrm{tr}}\nolimits H_0`$, $`\sigma=\det H_0/N`$ at launch. Write $`P_i`$ for the true symmetric logarithmic derivatives on the two rays, using elapsed time from launch. The positive definite $`P_i`$ are decreasing. The two nonzero singular values of the placement are nondecreasing since $`(XX^t)^{\displaystyle\cdot}=2X P_i X^t`$ in the fixed plane. Consequently

```math
 \|P_i\|\le p=\sqrt{2(U_0+h)/\sigma},\qquad
 \int_0^\infty \|P_1-P_2\|_F^2\,dt\le\epsilon\delta/\sigma .
```

The second assertion is (W4) since $`\mathcal B(\infty)\le2\epsilon\delta`$ by the calculation in (W8). A Lipschitz constant for $`L(H)`$ on $`H\succeq\sigma\,\mathrm{Id}`$ is

```math
                 L_0=\tfrac32\sum_i c_i/(\sigma^{5/2}|b_i|).
```

This uses the pair vectors and charges in mass coordinates. For $`4p\eta\le1`$ the Gram norms up to $`\eta`$ are at most $`2N`$ by Gronwall, and subtracting their equations gives
$`\|\Delta H\|_F\le8N\int_0^\eta\|\Delta P\|_F\,dt`$ on that interval. Take a time where the squared norm of $`\Delta P`$ does not exceed its integral bound divided by $`\eta`$, then integrate the difference Riccati equation back to zero. It follows that the difference of **each ordinary velocity component** at a fixed center velocity is at most

```math
      (1+2p\eta+8L_0 N\eta^2)
            \sqrt{\frac{N\epsilon\delta}{\min_i m_i\,\sigma\eta}} .
                                                                    \tag{W12}
```

The bound uses only local constants and the two scalar errors. It does not propagate an initial error for infinite time.

## Five limiting launches for the same starting triangle

Use the unequal masses $`(3,4,5)`$, $`G=2/63`$ and positions $`(-4/7,0),(3/7,0),(1/3,1)`$ as in the mixed-ray calculation. Prescribe zero center velocity, zero spin and energy $`35/24`$. All five limiting velocity Grams at infinity are identical. The table gives the selected escape cosine and the first body's initial velocity. Every entry after the two input columns is within $`4\cdot10^{-9}`$ of its exact value.

| $`D`$ | $`c_b`$ | Escape cosine | Horizontal velocity | Vertical velocity |
|---:|---:|---:|---:|---:|
| 0 | any | 0.176810863 | $`-0.547878948`$ | $`-0.447815123`$ |
| 1 | $`-1`$ | $`-0.588553126`$ | $`-0.482240949`$ | $`-0.354808843`$ |
| 1 | 0 | 0.094509633 | $`-0.542668482`$ | $`-0.437871399`$ |
| 1 | 1 | 0.750541419 | $`-0.575810125`$ | $`-0.530652712`$ |
| 4 | 0 | 0.064494424 | $`-0.540690450`$ | $`-0.434286922`$ |

The solver (`distant_launch.py`) uses a secant proposal for the auxiliary cosine. All returned enclosures use (M1) and (W9)–(W12) independently of that search. The replay (`verify_distant.py`) also checks the auxiliary momentum by integrating physical Jacobi vectors to $`s=19`$ with a different tail estimate. In (W6) a valid error constant is $`2^{1/6}\sqrt C/(1-2^{-1/3})<18`$ here, with $`C`$ from (NC9). Indeed split the velocity variance on $`[0,2L]`$ into its two equal parts and sum the differences of the means dyadically. Thus for $`t\ge e^{19}`$ in ordinary coordinates $`|x|\le15t^{2/3}`$ and $`|y|\ge t-15t^{2/3}`$, including the shift of time origin. Apply the same torque integral with these looser bounds. The resulting intervals contain the enclosures from (W9)–(W11). This tests the angular sign and scaling by an independent calculation from the auxiliary velocity. The two calculations share the initial action certificate.
