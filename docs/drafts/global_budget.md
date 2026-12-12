# Estimating the cost of the common equations

[Subject index](README.md#the-seven-pass-experiment-and-its-methods) · [Reader’s guide](../Seven.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

<details>
<summary>Definitions and results used below</summary>

* [G · Motion between two prescribed shapes and sizes](gram_arcs.md)

</details>

For positive masses, ordinary initial conditions and **nonzero angular momentum**, there is a computable length $`b>0`$ from the full initial state, independent of horizon. The following statements hold for the simultaneous regularization.

* The diameter always exceeds $`6b`$, including at binary collisions. This is a quantitative form of the separation behind [Sundman's construction](https://doi.org/10.1007/BF02422379).
* In either time direction the transformed length through physical time $`H`$ is at most $`C_m(1+H/b^{3/2})`$, where $`C_m`$ depends only on masses and $`G`$ with the scale restrictions below. The number of strict pair-distance minima satisfies a bound of the same form, even for arbitrarily close or degenerate extrema.
* The dependence on $`b`$ is sharp in order for the family with fixed energy, angular momentum and size constructed in the encounter lower bound. The universal counting constant obtained by algebraic elimination is not evaluated here.
* For the specified interacting spatial benchmark a separate, explicit calculation bounds the work to enclose positions and 36 minimum distances without a trajectory. This does **not** certify the count of seven interior minima in advance.

The calculations use only initial data and exact inequalities. Price computation (`global_budget.py`) and arithmetic checks (`verify_global_budget.py`).

## An isolation scale that works forever

Use $`m_i`$, $`M=\sum m_i`$, $`m_*=\max m_i`$, $`w_{ij}=m_i m_j`$, $`W=\sum w_{ij}`$, $`c_i=G w_i`$, $`c_*=\max c_i`$, $`c_0=\min c_i`$, $`c_S=\sum c_i`$. For a chosen pair let $`x`$ be its relative displacement and $`y`$ the displacement of the third body from its center. The reduced masses are $`\mu=m_i m_j/(m_i+m_j)`$ and $`\nu=(m_i+m_j)m_k/M`$. Subscripts $`\min,\max`$ take the three possible values. Put $`E_\pm=\max(\pm E,0)`$. For trial scale $`b>0`$ write

```math
 \begin{gathered}
 D=6b,\quad K_b=E_++c_S/b,\qquad A=2GM,\\
 V=\max\{\sqrt{2K_b/\nu_{\min}},\ \sqrt{2A/b},\ V_{\rm init}\},
 \qquad V_o=3V/2,\\
 L_b=\sqrt{2\mu_{\max}(K_b b^2+c_* b)} .
 \end{gathered}
```

Here $`V_{\rm init}`$ is the maximum initial outer speed for any pair initially closer than $`b`$, or zero for an empty set. In this section $`D`$ denotes a diameter threshold.

Suppose the diameter is at least $`D`$ up through the interval under consideration. If all gaps are at least $`b`$, then $`K\le K_b`$. If a gap $`r=|x|<b`$, the other distances exceed $`5b`$ and $`|y|\ge5b`$. The two outer gaps are also at least $`|y|-b`$, so $`|\ddot y|\le A/|y|^2`$. The pair cannot change within such a close episode. At entry the exterior speed is at most $`V`$ by the initial or kinetic bound. On any connected speed excursion above $`V`$,

```math
              (|y|^2)''\ge 2V^2-2A/(5b)>V^2 .
```

On every compact subinterval of the excursion, take a minimum time $`t_m`$ of $`|y|^2`$. Convexity gives $`|y|^2\ge25b^2+V^2(t-t_m)^2/2`$, including when the minimum is at an endpoint. Integrating the acceleration over this bound costs at most $`\pi\sqrt2 A/(5bV)<V/2`$. This proves the uniform exterior speed bound $`V_o`$. It applies across regularized binary events because the exterior acceleration is continuous there. Meanwhile the inner kinetic energy is at most $`K_b+c_*/r`$ and $`\mu r|\dot x|\le L_b`$.

Now choose $`b`$ with initial diameter greater than $`D`$ and

```math
    |J|>\max\left\{D\sqrt{2K_b W/M},\ L_b+D\nu_{\max}V_o\right\}.
 \tag{G1}
```

The right side tends to zero as $`b\downarrow0`$ for fixed ordinary initial data. At a first touch of $`D`$, if no pair is close then $`I\le D^2W/M`$ contradicts (G1) by $`|J|^2\le2IK_b`$. If one is close, the Jacobi decomposition gives $`|J|\le L_b+\nu_{\max}D V_o`$ since $`|y|`$ is at most the diameter. The same inequality extends to a binary by continuity. Hence there is no touch. The bounds apply in reverse time as well. No triple collision can occur.

## Length of the transformed interval

Write $`r_m=\sqrt I`$, $`R`$ for the perimeter and $`w_0=\min w_i`$. The following are valid upper bounds on $`|\dot r_m|`$, $`r_m`$, $`R`$, and $`1/(h\sqrt R)`$, where $`h`$ is the compact velocity factor of the polynomial flow.

```math
\begin{split}
 B_* &= \max\{\sqrt{2 K_b},\ L_b/(D\sqrt{w_0/M})+\sqrt{\nu_{\max}}V_o\},\\
 r_{\rm top} &=r_m(0)+B_* H,\qquad R_{\rm top}=3\sqrt{M/w_0}\,r_{\rm top},\\
 P_*&=m_*K_b/2+m_* c_* /(2D)+\nu_{\max}^2V_o^2/4,\\
 L_h^2&=(2D)^{-1}+|E|/c_*+\alpha_* P_* /(2c_*) .
\end{split}
```

Indeed $`r_m\ge D\sqrt{w_0/M}`$. Bound $`I'/2`$ in Jacobi coordinates and use $`\sqrt\nu |y|\le r_m`$ for the outer term, or use the full kinetic bound when far from binary. To check $`P_*`$, the weighted variance in the momentum gauge is $`\sum_{i<j}\rho_i\rho_j|P_i-P_j|^2`$. The three differences are the centered body momenta up to sign. Away from close episodes every coefficient is at most $`1/4`$, giving at most $`m_*K_b/2`$. In a close episode the two inner body momenta have coefficients at most $`r/(2R)`$, by $`\rho_i\le1/2`$, and also at most $`1/4`$. Their total squared norms are at most $`2m_*(K_b+c_*/r)`$. The exterior momentum is bounded by $`\nu V_o`$. Since $`R\ge2D`$, the stated estimate follows. Use the gauge identity for $`1/(R h^2)`$.

Let $`J_U=\int_0^H U\,dt`$. One bound is $`J_U\le B_*r_{\rm top}-I'(0)/2+2E_- H`$ by the virial identity. Here and below use the initial derivative in the chosen time direction. To get a bound independent of the initial size, set $`V_b=\sqrt{2(E_++2c_S/b)/\mu_{\min}}`$. Consider episodes with $`r<b`$ reaching $`b/2`$ or closer, intersected with the time interval. There are at most $`1+2HV_b/b`$ of them, since every entrance except a possible initial episode spends at least $`b/(2V_b)`$ in the outer part of the band. In any such episode the inner virial equation gives

```math
       \mu(x\cdot\dot x)' \ \ge\
       c_i/r -2E_- -\nu_{\max}V_o^2-G\mu_{\max}m_* /(8b).
```

Indeed $`2K_{\rm in}=2E+2U-\nu|\dot y|^2`$, and each outside acceleration has magnitude at most $`Gm_* /(4b)^2`$. The singular virial derivative is integrable across binaries and the inner virial itself is continuous. On summing and bounding all remaining potential terms everywhere by $`2c_S/b`$ we obtain

```math
 J_U\le 2L_b(1+2HV_b/b)
       +H\left(2c_S/b+2E_-+\nu_{\max} V_o^2+G\mu_{\max}m_* /(8b)\right).
 \tag{G2}
```

Finally $`\Pi\sum c_i/\rho_i\ge c_0/4`$, since $`\sum\rho_i=1`$ and each $`\rho_i\le1/2`$. The clock gives

```math
                    S\le 4 L_h J_U/(C c_0).
 \tag{G3}
```

If necessary decrease $`b`$ so $`b|E|\le c_S`$ and $`b\nu_{\max} V_{\rm init}^2\le c_S`$. Now $`L_h=O(b^{-1/2})`$, $`L_b=O(b^{1/2})`$, $`V_o,V_b=O(b^{-1/2})`$. This proves the asserted form. At fixed masses and constants in the many-minima family with initial close scale $`\varepsilon=1/(100n^2)`$, one may take $`b=c\varepsilon`$ for a sufficiently small *fixed* $`c<1`$. In fact $`V_{\rm init}=0`$, (G1) holds since its right side is $`O(\sqrt{c\varepsilon})`$ and the spin is fixed and nonzero, and the two scale restrictions hold. For the triangular benchmark the script checks the restrictions without further reduction.

## Counting even poorly separated encounters

For a pair $`i`$ the derivative of its distance in the new parameter has sign given by the polynomial $`g=U_i\cdot X_i`$, since $`r_i'=2 a^2 d_i g`$. Append the bounded coefficients to the compact flow as additional variables with zero derivatives. Let $`\partial`$ be its polynomial Lie derivative. The increasing chain of ideals generated by $`g,\partial g,\ldots`$ stabilizes in a polynomial ring over the rationals. Hence, for an effectively findable $`N\ge1`$,

```math
             \partial^N g=\sum_{j=0}^{N-1}a_j\,\partial^j g
```

with polynomial $`a_j`$. Ideal membership or enumeration of rational polynomials eventually finds a representation. This use of polynomial differential ideals is related to [Novikov and Yakovenko on oscillation bounds](https://www.wisdom.weizmann.ac.il/~yakov/lleida.pdf). The coefficient sums give a uniform $`A`$ with $`\sum |a_j|\le A`$ on the real compact box.

If the scalar output has $`N`$ distinct zeros on an interval of length $`\delta\le1/(2+2A)`$, every derivative below order $`N`$ has a zero there by Rolle. Its supremum is bounded by $`\delta^{N-j}\sup|g^{(N)}|`$ by successive integration. The relation then forces $`g^{(N)}=0`$ on that interval, and $`g`$ vanishes identically by analyticity. This case has no strict minimum. Covering a parameter interval of length $`S`$ bounds the strict minima by $`(N-1)(1+\lceil S/\delta\rceil)`$ per pair. This counts binary contacts as well, because the physical clock preserves order. It gives no separation, simplicity or observability margin. In conjunction with (G2)–(G3) and the $`100n^3`$ example, the worst-case exponent $`3/2`$ in inverse isolation length cannot be reduced for fixed positive horizon. The example also forces transformed length of order at least $`n^3`$ for this flow.

The same reasoning bounds isolated zeros of any fixed polynomial observable of the compact flow. It can, for instance, count isolated syzygies via the squared area. Identical vanishing has to be separated from isolated events.
## A uniform inverse clock estimate

The price has to include the singular clock inversion. In the notation of the polynomial flow, on a prefix of physical length $`H`$ put

```math
 h_0=(L_h\sqrt{R_{\rm top}})^{-1},\quad
 b_0=d_{\min} k_{\min} h_0^2/2048,\qquad
 c_t=C(2D)^{3/2} h_0 b_0^2/768 .
```

Every transformed interval of width $`0<\delta\le b_0/2^{24}`$ in the prefix advances the physical clock by at least $`c_t\delta^3`$. In particular the following algorithm has no dependence on a minimum pair separation.

Indeed, if $`u=|U_i|\le1/2`$ then $`\rho_j,\rho_k\ge1/4`$ by the triangle inequality. The normalized energy equation gives

```math
          \left||V_i|^2-k_i h^2\right|\le16(4u+5u^2)\le144 u .
```

For instance all terms except the $`i`$th diagonal one are bounded by the right side before the factor $`16`$ using $`|Z_\ell|\le\sqrt{\rho_\ell}`$ and $`||V_\ell|^2-k_\ell h^2|\le1`$. Hence at $`u\le b_0`$, $`|V_i|\ge\sqrt{k_{\min}}h_0/2`$, and the formula for $`U_i'`$ gives

```math
          |U_i'|\ge d_{\min}\sqrt{k_{\min}}h_0/16-12u\ge b_0 .
```

The real majorants of the compact system give $`|U_i'|\le272`$ and $`|U_i''|\le15\cdot272^2`$ by differentiation. If all $`|U_i|`$ are at least $`b_0`$ at the midpoint, they remain at least $`b_0/2`$ throughout. The two larger $`\rho`$ are at least $`1/4`$, so this gives more than the claimed bound. Otherwise project the small $`U_i`$ on its unit derivative direction at the midpoint. The projected derivative exceeds $`b_0/2`$ throughout by the second derivative estimate. Integrating the square of the projection gives at least $`b_0^2\delta^3/48`$, by the variance identity using pairs of points. The other two $`\rho`$ stay at least $`1/4`$ because $`|U_i|<1/2`$ throughout. Multiply by $`C a^3 h`$ to obtain the asserted lower bound.

## An explicit guaranteed arithmetic price

This calculation prices a conservative Taylor algorithm. The fast residual verifier used for the physical experiments has its own success test. We count scalar additions, products, divisions, comparisons and directed roundings. Bit sizes and the distinction between work and physical-time steps are important.

Use the 30 bounded variables and scaled steps $`\Delta=2^{-14}`$. Include the nine fixed coefficients as constant coordinates. If $`S_*`$ is the bound (G3), allow $`n=\lceil S_*/\Delta\rceil+1`$ blocks. For the benchmark take $`H=13`$, observations up to $`H-1`$, and radius $`\epsilon=5\times10^{-20}`$ even for the positions. We use the following conservative dyadic choices, with lower bounds for denominators and upper bounds for numerators.

```math
\begin{split}
  j&=\max\{14,\lceil\log_2(512R_{\rm top}/\epsilon)\rceil,
                            \lceil\log_2(2^{24}/b_0)\rceil\},\quad \delta=2^{-j},\\
 p_*&=\left[2(2+R_{\rm top}/R(0)+H/(C a(0)^3))\right]^{-1},\\
 L_*&=2^{16}\max(1,R(0),C a(0)^3)/p_*^4,\\
 \eta&=\min\{1/16,\epsilon/8,c_t\delta^3/8\},\\
 p_{\rm out}&=4+\lceil\log_2\max(8/p_*, L_*/\eta)\rceil,\\
 k&=p_{\rm out}+n+12,\qquad
 P=k+40000+4\lceil\log_2(k+2)\rceil.
\end{split}
\tag{G4}
```

Here $`k`$ is the Taylor degree and $`P`$ the number of fractional bits. Dyadic approximations of the compact initial data, constants and the two scale readouts are taken within $`2^{-k}`$ in the block norm. This is fixed algebraic preprocessing of the input. For example the benchmark has rational initial perimeter $`12`$ and $`C a(0)^3`$ is a single square root. None of these choices requires a computed orbit.

**Error per block.** For a power series in the unit step variable use the sum of the block norms of its coefficients. The exact series has norm at most $`(1-3808\Delta)^{-1/14}<1.02`$ and its part above degree $`k`$ has norm below $`2^{-k}`$ by using the same bound at $`2\Delta`$, where it is below $`1.05`$. For inputs of norm at most $`1.03`$, the integral of the field times $`\Delta`$, projected to any degree, has Lipschitz constant at most

```math
                    \Delta\,15\cdot272\cdot1.03^{14}<0.4 .
```

This follows by applying the absolute product estimates to a series with one additional perturbation variable and taking the coefficient linear in it. Integration has norm at most one before the factor $`\Delta`$.

For clarity, a crude rounding bound suffices. In the acyclic graph in the code the 39-input form has 951 nodes. At input norm $`1.03`$ every exact intermediate scalar series has absolute coefficient sum below $`2^{20}`$ even with a separate norm allowance of $`1.03`$ for each coordinate, by replacing all operations by absolute sums and products in the verified graph. At a fixed approximate state polynomial, rounding each multiplication and addition to $`P`$ fractional bits costs at most $`4(k+2)^2 2^{-P}`$ in coefficient sum per node before propagation. A bound on earlier errors smaller than one grows by at most a factor $`2^{23}`$ in a product, including its two arguments and quadratic term. Thus even allowing a factor $`2^{24}`$ per node, conversion to block norms and the final integrations, the total defect in one truncated integral recurrence is below $`2^{-k}`$ by (G4). The same estimate holds for each prefix of the coefficient calculation. The recurrence is causal since degree $`m+1`$ uses only degrees through $`m`$.

If $`e`$ bounds the incoming state error, the error through the computed degree is at most $`(e+2^{-k})/(1-0.4)`$. This estimate applies inductively to prefixes, since each successive degree uses a previous prefix lying within norm $`1.03`$. Including the exact tail, the error everywhere in the block is at most $`2e+4\cdot2^{-k}`$. Summing the dyadic coefficients exactly at the next center adds no error. Induction over $`n`$ blocks keeps the error below $`2^{-p_{\rm out}}`$, with ample room in the assumed norm ball.

**Reading the answer.** Stop as soon as the estimated endpoint clock exceeds $`H-1/2`$. Until the true clock reaches $`H`$ one has $`p\ge2p_*`$ from the projective definition. On the single block that could overshoot, $`|\lambda|\le9`$ gives $`p\ge p_*`$ and $`|\gamma|\le8`$ gives $`R\le2R_{\rm top}`$. For centered positions, distances and the clock the rational formulas use

```math
 R=R(0)b_{\rm pr}^2/p^2,\qquad
 x_i=R Q(U_i),\quad r_i=R\rho_i,\qquad t=C a(0)^3 z/p^3 ,
```

where $`b_{\rm pr}`$ is the bounded scale coordinate, distinct from the isolation length. Differentiating on $`p\ge p_*/2`$, with other bounded coordinates of magnitude at most two, bounds every scalar readout error by $`L_*`$ times the maximum input error, including the constant factors. For instance $`\|DQ(U)\|\le2|U|`$, and a centered body is a combination of two edges with sum of absolute coefficients at most one. Thus errors are below $`\eta`$, proving inductively that no second overshoot block is used. The block budget suffices to pass the stopping level. Uniform drift can be added at the exact queried physical time.

Sample each block at mesh $`\delta`$ including its endpoints by exact rational evaluation of the dyadic approximant. For a requested physical window $`[l,r]`$, include the left sample of each mesh cell whose two endpoint clock estimates, enlarged by $`\eta`$ at each end, bracket some part of the window. This includes all cells actually meeting the window. Each selected sample is at parameter distance at most $`2\delta`$ from the true window by the cubic estimate, since a false overlap can cost at most $`2\eta`$ in the clock. If the very last cell crosses $`H`$, the same comparison uses just the part up to $`H`$ when a clock below $`H-1`$ is queried. Each physical point of the window is within $`\delta`$ of a selected sample. In parameter time the centered body speeds and gap derivatives have magnitude at most $`16R`$, from $`x_i'=2R L(U_i)P_i^*`$ and $`r_i'=2R\, U_i\cdot P_i^*`$. Thus taking the least sampled gap costs at most $`\eta+64 R_{\rm top}\delta<\epsilon`$ in either direction. Singleton windows give the position calculation.

**Accounting.** Charge $`2^{16}(k+2)^2`$ scalar operations per full Taylor block by direct convolution, including the coefficient loops and recentering. Charge $`256(k+2)+512H`$ per mesh sample for Horner evaluation, projection and tests against all unit windows. Exact algebraic initialization uses a fixed number of operations with directed square roots, or can be done by rational bisection within the spare linear allowance. The peak denominators for exact Horner evaluation have bit lengths $`O(P+jk)`$ for dyadic sample nodes before the fixed number of projection operations. The benchmark price is

```math
\begin{array}{lr}
 b & 2^{-26}\\
 S_* & <2.809\,10^{15}\\
 n & <4.602\,10^{19}\\
 p_{\rm out},\ j & 592,\quad 96\\
 \text{Taylor work} & <6.39\,10^{63}\\
 \text{work including windows} & <2.63\,10^{66}.
\end{array}
```

These are **scalar** counts. The integers at this worst-case price would themselves be impractically long. Compare the bound of $`10^{176}`$ for the switched solver and these observables. No pointwise time price alone proves a number of strict minima under a cutoff.

## Polynomial work in accuracy without the observation mesh

The exponential dependence on requested accuracy in the observation mesh is avoidable. Keep (G4) for the integration and use $`O(j)`$ comparisons per window boundary within a block by bisection. At a clock estimate within $`2\eta`$ of the target, the cubic lower bound places the true boundary within $`\delta`$ if inside the block, or the correct clamped boundary within $`\delta`$ otherwise. The same is true after bisection to width $`\delta`$. One can equivalently bisect twice, retaining a left bound by discarding only certified earlier values and a right bound by discarding only certified later ones. Intersect with the block, skipping only certified disjoint windows. This produces a covering subinterval extending at most $`2\delta`$ beyond the true window in parameter distance, with the same endpoint treatment as above.

For a gap the approximate function on each subinterval is a rational function $`N/D`$ with positive denominator, numerator degree at most $`4k`$ and denominator degree at most $`2k`$. The sign of its derivative is that of the polynomial $`N'D-ND'`$ of degree at most $`6k`$. Convert it to Bernstein coefficients on that interval by exact arithmetic. If the coefficients have one weak sign, use endpoints. Otherwise bisect by de Casteljau subdivision until the width is at most $`\delta`$ or each remaining interval is monotone. Retain all splitting endpoints. For the zero polynomial endpoints suffice.

The sum of the sign variations of the two children, deleting zeros, is at most that of the parent. In fact their coefficient lists concatenate at the common midpoint coefficient. Starting with the parent list, insert the pairwise averages and delete the old interior entries, then repeat on the shorter interior row. This gives the concatenated subdivision polygon, and neither insertion between neighbors nor deletion increases variations. Thus at most $`6k`$ intervals need subdivision at any level. At depth $`O(j)`$ the same true gap Lipschitz estimate controls the unresolved pieces. On a certified monotone piece, endpoint minima of the approximant have the uniform readout error already proved. Hence the minimum is found to the required tolerance in polynomial work. With ordinary rational arithmetic and common denominators, the subdivisions use $`O((j+1)(k+1)^3)`$ operations per window per block. Initial conversion uses binomial coefficients with $`O(k)`$ bits each, dyadic affine substitution of denominator length $`O(j)`$ and at most $`O(k)`$ such factors per monomial. A common denominator may use their product. Each subsequent level adds at most $`6k`$ binary places to that denominator. Coefficient bit lengths are therefore polynomial as well.

This proves polynomial bit cost in transformed length, requested bits and the logarithmic input and readout scale bounds, without a root-separation hypothesis for these observables. On an actual total-collision tail the normalized shape converges to a collision-free central shape, $`R\asymp (T-t)^{2/3}`$ and $`h`$ stays bounded below by the gauge identity and the energy estimate $`K=O(1/R)`$. Thus $`dt/ds\asymp T-t`$ there. The transformed length to a remaining time $`\varepsilon`$ is $`O(\log(1/\varepsilon))`$ for that fixed orbit. This last statement assumes occurrence and gives no uniform onset time for arbitrary input data.
