# Bounding earlier lineups

[Subject index](README.md#earlier-lineups-and-exact-decisions) · [Reader’s guide](../StartingData.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

<details>
<summary>Definitions and results used below</summary>

* [K · How the number of launches changes](collapse_count.md)
* [S1–S4 · Excluding an earlier lineup](shape_barrier.md)

</details>

The slow part of the search at zero spin is a long visit to an almost collinear, almost homothetic configuration. A quantitative estimate is possible even if the actual motion passes through binaries. We use the normalized size, area and velocity variables of (S1) and the bounded polynomial clock $`s`$.

**Theorem L.** Fix positive masses and $`G`$, and an upper bound $`B`$ for both the initial normalized potential $`\mathcal U_0`$ and $`E r_0`$. Assume zero angular momentum and $`E\ge0`$. Suppose initially $`0<\sigma_0=|\det Y_0|`$. Use any fixed sufficiently small $`\delta`$ from (S3). Then the following bounds hold with constants depending only on those fixed data.

1. The length in $`s`$ needed to enter the open disjunction (S4) is $`O(1+\log(1/\sigma_0))`$, whether or not total collision occurs.
2. The number of line-ups on the prefix before entry is at most

```math
       \frac{1}{\pi}\max_i\sqrt{(8\lambda_i/U_i-9)_+}
                         \log(1/\sigma_0)+O(1).
 \tag{L1}
```

Here $`U_i`$ and $`\lambda_i`$ are the unit-size potential and unoccupied force eigenvalue at each Euler ordering. The number of actual binary collisions on this prefix is $`O(1)`$.
3. For a collapsing launch these count bounds cover **the entire orbit up to total collision**. At equal masses the coefficient of the logarithm in (L1) is optimal. When all three Euler shapes spiral, the radius up to the end of the search is bounded below by $`c r_0\sigma_0^4`$ with $`c>0`$. The exponent four is also optimal at equal masses.

The additive constants are not evaluated numerically. The logarithm is natural. The scope is uniform away from binary shapes at the starting time. Arbitrarily close **later** binary encounters are allowed. A single line-up is counted at each distinct time, including a binary. This counts events on one orbit, unlike the count of all possible velocities in Theorem K.

## Compactness before entry

Restrict to the incoming part with $`d\ge\kappa+\delta`$ before (S4). There

```math
 -2\sqrt B\le v\le-\sqrt{2(\kappa+\delta)},\qquad
 \kappa+\delta\le d\le B,\qquad 0\le k=Er\le B .
```

The inequalities follow from the initial bounds, $`r`$ decreasing, $`d`$ nonincreasing and $`v`$ nondecreasing. They hold along the entire prefix by continuity across binaries.

In the normalized Hamiltonian lift write $`H_c`$ for the velocity normalization factor called $`h`$ in the polynomial flow. On this prefix $`H_c`$ is bounded **below** by a positive constant. To see this rescale each instantaneous state by similarity to $`r=1`$, so energy becomes $`k`$ and dilation becomes $`v`$. The perimeter is bounded above and below. Only one pair can be very close. In that pair's Jacobi coordinates $`x,y`$ of reduced masses $`\mu,\nu`$, with $`\varepsilon=|x|`$, kinetic energy gives $`|\dot x|=O(\varepsilon^{-1/2})`$. The bounds on dilation and zero spin give

```math
 \nu y\cdot\dot y=v-\mu x\cdot\dot x,\qquad
 \nu y\wedge\dot y=-\mu x\wedge\dot x .
```

Thus $`|\dot y|=O(1)`$ since $`|y|`$ is bounded below. The weighted variance identity for the momentum gauge gives the claimed bound on $`H_c`$ as in (3) of the polynomial flow. Away from close pairs it follows directly from energy. The core and its parameters are compact after taking closure, with $`k,v,d`$ continuous functions there, including at a binary. Indeed at rescaled radius one the scale $`R/r`$ is recovered from the core shape by the positive mass norm, and dilation is the lifted momentum pairing. Write $`R`$ for perimeter and $`\Pi`$ for the product of the three perimeter fractions. We have

```math
            \frac{d\tau}{ds}=C (R/r)^{3/2}H_c\Pi .
 \tag{L2}
```

It is bounded above, and positive except at isolated binaries. A limit point having a binary has nonzero derivative of the vanishing Hopf vector, by $`H_c>0`$ and the polynomial energy constraint.

Choose disjoint small neighborhoods of the incoming Euler rest points away from all binaries. Use the oriented shape, the shape velocity and $`k`$ as reduced coordinates. Divide the prefix into unit $`s`$ intervals and at most one shorter remainder. Every full interval not contained in one of these neighborhoods costs a uniformly positive increase of $`v`$. Otherwise a subsequence of translated core intervals converges to a solution of the compact flow with $`v`$ constant. On each ordinary open part the identity $`v'=k+\|w\|^2/2`$ in $`\tau`$ forces $`k=0,w=0`$, hence central shape. The equilateral case violates $`d\ge\kappa+\delta`$. Such a constant Euler segment extends across the whole unit interval by uniqueness, contradicting the presence of points outside its neighborhood. Thus only boundedly many unit intervals are left over. Merge consecutive intervals of the same Euler type. There are now boundedly many visits, each possibly very long. The remaining total length in $`s`$ is bounded.

## Control between visits, including a binary

Let $`g`$ be the oriented planar determinant of the first two perimeter-normalized edge vectors $`Q(U_0),Q(U_1)`$. It is polynomial in the core coordinates. It is the signed normalized mass area times a smooth factor bounded above and below by positive constants, up to a constant sign. Its zeros are precisely line-ups. With $`\partial`$ the Lie derivative in $`s`$ of the bounded polynomial system, including the parameters as constant variables, choose a finite $`N\ge2`$ with

```math
       \partial^N g=\sum_{j < N} c_j\partial^j g
```

for polynomials $`c_j`$. This follows by stabilization of the increasing polynomial ideals, or one can differentiate a relation of smaller order. The vector $`J=(g,\partial g,\ldots,\partial^{N-1}g)`$ solves a linear homogeneous system with bounded coefficients on the compact set. Thus passage through the leftover intervals changes $`\log|J|`$ by at most a bounded amount in total. The norm is nonzero since $`g`$ starts nonzero. Also only boundedly many zeros lie in these intervals. In fact, on an interval of length $`\Delta<1`$ with $`N`$ distinct zeros, successive applications of Rolle and integration give $`\sup|\partial^jg|\le\Delta^{N-j}\sup|\partial^Ng|`$. Choosing $`\Delta(1+\sum\sup|c_j|)<1`$ gives a contradiction. This argument applies through a zero of the physical clock derivative. It also proves the binary count, since the Euler neighborhoods contain no binary. For background on polynomial differential ideals and zero counts see [Novikov and Yakovenko](https://www.wisdom.weizmann.ac.il/~yakov/lleida.pdf).

Inside an Euler neighborhood let $`\alpha=\det Y`$ be signed area, with prime denoting $`\tau`$ derivative. There

```math
   \alpha''+\tfrac v2\alpha'
         +(\mathop{\mathrm{tr}}\nolimits L(Y)-2\mathcal U+4\|w\|^2)\alpha=0.
 \tag{L3}
```

Indeed $`\det w=-\det Y\,\|w\|^2`$ by horizontality and unit norm. In the normalized acceleration $`v^2/2-v'=\mathcal U-\|w\|^2`$, so $`k`$ cancels. Equation (L2) is bounded above and below by positive constants there. It follows that $`|J|`$ is comparable to $`\|(\alpha,\alpha')\|`$. The first two entries give the lower comparison. Higher derivatives are bounded by the same norm by differentiating (L3), the clock factor and the smooth area multiplier on this compact regular neighborhood.

## Cost and oscillations during one visit

Use the shape sphere after quotienting planar rotations. The rotation action is free at every nonzero placement, even at a line-up. The signed shape coordinates and their velocities are smooth there. Near an incoming Euler point use $`v=-\sqrt{2(\mathcal U+k)-\|w\|^2}`$ and $`k'=vk`$. On the equator the longitudinal shape Hessian is positive by strict convexity in the ordering angle. This gives one positive and one negative eigenvalue in the longitudinal mode. Reflection of shape across the equator decouples the transverse mode, given by (L3). Its eigenvalues are

```math
                 \gamma\pm\sqrt{9U/8-\lambda},\qquad
                 \gamma=\sqrt{2U}/4 .
```

They have positive real parts since $`\lambda>U`$. The $`k`$ direction is stable. The reduced rest point is hyperbolic even at a repeated transverse eigenvalue. These are the same modes that underlie the spiraling criterion in [Moeckel, Montgomery and Sánchez Morgado](https://arxiv.org/pdf/1705.00723#page=3) and the long blocks of line-ups in [Moeckel and Montgomery](https://arxiv.org/pdf/1412.2263#page=9).

For a visit of length $`L`$ in $`\tau`$, local time $`0\le t\le L`$ in this paragraph, the distance to the rest point is bounded by

```math
                        C_1(e^{-ct}+e^{-c(L-t)}).
 \tag{L4}
```

To verify this estimate write the reduced system as $`x'=Ax+N(x)`$, $`N=O(|x|^2)`$. Integrate the stable projection forward from 0 and the unstable projection backward from $`L`$. Choose $`2c>0`$ below the spectral rates in both directions, so that the two kernels are bounded by $`C_2 e^{-2c|t-u|}`$. Convolution with $`e^{-ct}+e^{-c(L-t)}`$ preserves this bound up to a constant independent of $`L`$. Shrink the neighborhood until $`\sup |N(x)|/|x|`$ times that constant is less than $`1/2`$. Taking the weighted supremum and absorbing proves (L4), including the case of a Jordan block. Consequently the coefficient perturbations from the limiting matrix in (L3) have bounded integral independent of $`L`$, as do $`v+\sqrt{2U}`$ and $`v'`$.

If $`\omega^2=\lambda-9U/8>0`$, make a fixed linear change of the two transverse coordinates to put the constant part into dilation plus rotation. In polar coordinates the derivatives of log norm and lifted angle differ from $`\gamma`$ and $`\omega`$ by at most a constant times (L4), with orientation chosen for positive rotation. By making the neighborhood small the angle is strictly increasing. A zero of $`\alpha`$ is passage through a fixed line. Therefore

```math
 \Delta\log|J|=\gamma L+O(1),\qquad
 \#\{\alpha=0\}=\omega L/\pi+O(1),\qquad
 \log(r_{\rm in}/r_{\rm out})=4\gamma L+O(1).
 \tag{L5}
```

All constants are independent of the length of the visit.

For two real roots, including a double root, some fixed quadratic norm grows at least as $`e^{c_0t}`$ for $`c_0>0`$ on this transverse system. Indeed the negative of the limiting matrix is strictly stable, and its Lyapunov norm works after shrinking the neighborhood. The number of zeros is bounded independently of $`L`$. To include the critical case set $`\alpha=\exp(-\int v/4)\,f`$. Then $`f''+q(t)f=0`$, with

```math
             q(t)\le C_3(e^{-ct}+e^{-c(L-t)}),
```

because the limiting coefficient $`\lambda-9U/8`$ is nonpositive. If there are two zeros $`b_1<b_2`$ inside $`[D,L-D]`$, use
$`|f(t)|^2\le\min(t-b_1,b_2-t)\int_{b_1}^{b_2}|f'|^2`$.
Integration by parts gives $`\int |f'|^2=\int q f^2`$. The multiplier on $`\int|f'|^2`$ is at most $`2C_3e^{-cD}/c^2`$, less than one for fixed large $`D`$. This is impossible. The two end intervals of bounded length have bounded counts by the preceding zero estimate.

Finally $`|J(0)|\ge c_1\sigma_0`$ and $`|J|`$ is bounded above. Each visit costs at least a positive multiple of its length in log norm, up to a bounded loss. The total available log increase is at most $`\log(1/\sigma_0)+O(1)`$ including the bounded losses. Summing (L5) and the real-root estimates proves (L1), the length bound using (L2), and the radius bound in the all-spiraling case. Strict entry can be obtained with at most one extra unit interval after the closed prefix. The same estimates hold to the infimum of the entry times. On collapse, (S3) forbids all further line-ups.

For sharpness use the $`j`$-th isosceles turning height of Theorem K as the initial placement, with its $`j`$-crossing launch. Then $`\sigma_0\asymp H_j`$ and $`\log(1/H_j)=j\pi\sqrt{5/51}+O(1)`$ by (K6). The equal-mass coefficient in (L1) is exactly $`\sqrt{51/5}/\pi`$. In reverse from this turn to a fixed sufficiently late turn in the ejection description the trajectory stays in the incoming Euler neighborhood, and $`d`$ stays above $`\kappa+\delta`$ for sufficiently small fixed $`\delta`$. On the fixed turn $`|J|`$ is a fixed positive quantity, on the initial turn $`|J|\asymp\sigma_0`$ by $`\alpha'=0`$. Equation (L5) gives the radius ratio comparable to $`\sigma_0^4`$. This proves both sharpness assertions. $`\square`$
