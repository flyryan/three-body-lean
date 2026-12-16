# Following the smallest size reached so far

[Subject index](README.md#prediction-and-computational-cost) · [Reader’s guide](../Prediction.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

<details>
<summary>Definitions and results used below</summary>

* [N · Deciding collapse by a deadline](finite_clock.md)
* [AA · Predicting positions through close encounters](fast_forecast.md)
* [AF · How many input digits are needed?](linear_precision.md)

</details>

The physical clock can be extremely ill conditioned near total collision. The **running minimum** of the mass radius has a different property. Its accuracy can be guaranteed for every input, including exact hits, without the reciprocal minimum anywhere in the cost bound.

Use ordinary starting data and the notation of Theorems AA and AE, and write $`X`$ for the centered positions in the mass metric. Put $`T`$ for the time of the first total collision, allowing $`+\infty`$. Define for $`t\ge0`$

```math
 \begin{aligned}
 m(t)&=\min_{0\le s\le t} R(s),\qquad Z(t)=m(t) X(t) &&(t < T),\\ m(t)&=0,\qquad Z(t)=0 &&(t\ge T).
 \end{aligned} \tag{AG1}
```

Here $`R=\sqrt I`$ is the size of the whole system. A zero pair distance by itself does not make it vanish.

**Theorem AG.** The following are uniform bit bounds with parameters as in AA. Query lengths are included in work. Errors are absolute, of size at most $`2^{-n}`$.

* At **every energy and angular momentum**, the pair $`(m,Z)`$ on $`[0,H]`$ can be evaluated in polynomial bit work in $`n+B_i+\log(2+H)+\Gamma`$. Input precision

```math
              O\big((1+\Gamma)(n+B_i+\log(2+H))\big)            \tag{AG2}
```

suffices. One compressed description supports arbitrary time queries there. At any time with $`m>0`$, division recovers the exact centered positions from the two exact outputs. Total collision by a specified deadline is equivalent to the single equality $`m(H)=0`$.
* For $`E\ge0`$, the all-future minimum $`M`$, the first time $`t_*`$ of this minimum, and the **unweighted** positions up to and including $`t_*`$ can be calculated in polynomial bit work in $`n+B_i`$, using $`O(n+B_i)`$ input places. Here $`M=0`$ and $`t_*=T`$ at total collision. Otherwise $`M>0`$ and $`T=\infty`$. The result includes the time of closest approach when the motion subsequently flies apart. One may evaluate the positions at $`\min(t,t_*)`$.
* With $`E\ge-H_0`$ for a supplied $`H_0>0`$, suppose it is promised that

```math
            T\le P=\frac{\pi\kappa}{\sqrt2 H_0^{3/2}},
       \qquad \kappa=G\sqrt{\frac{(\sum_{i < j}m_i m_j)^3}{\sum_i m_i}} .
```

Then the collision time and unweighted positions through it have polynomial bit cost in $`n+B_i+\log(2+H_0+1/H_0)`$ and linear input precision in that sum. The first-period restriction is substantive in view of Theorem N.

On compact ordinary input sets, (AG2) implies a uniform Hölder bound in the initial data for (AG1) at any bounded horizon. The nonnegative-energy closest-approach outputs have such a bound on compact sets even for the unrestricted future. This follows from the uniform input precision by using coincident finite names for two inputs closer than half the finest accuracy, or directly from (AF2). The exponent implicit in this assertion need not be the local exponent of any one near miss.

## A bounded record computation

At each large step of AA, use an overlapping test of whether its starting radius is small. For a chosen dyadic $`\delta\le1`$ either stop with $`R\le\delta`$ or proceed with $`R\ge\delta/2`$. This requires no equality test. By (AA3) all computed points then have $`R\ge c\delta`$ for a fixed $`c>0`$, unless stopping at the initial point. There can be no total collision in a step just taken. The proof of AA gives the same step count before this stopping rule as on any strict prefix with the indicated floor. In particular an infinite number of steps without stopping before a triple endpoint is impossible. The input bound in (AF1) uses $`B=O(B_i+\log(2+H)+|\log\delta|)`$ on this prefix. This is where an unknown minimum is eliminated. On the computed pieces optimize $`I`$ itself by the integer and real procedure for squared distances in AA. Taking the square root gives the required running minimum. Products of outputs need only $`O(B)`$ extra internal bits by (AA2).

On any remaining tail the record is at most $`\delta`$. To bound $`Z`$ independently of how violent a later rebound is, we claim that at every $`s<T`$, $`s\le H`$,

```math
           R(s)\le C(1+H)\left(2^{C B_i}+m(s)^{-1/2}\right).   \tag{AG3}
```

Apply the exterior-speed excursion estimate following (AA2) with threshold $`b`$ a sufficiently small fixed multiple of $`\min(1,m(s))`$ on the prefix through $`s`$. The diameter exceeds $`6b`$ there and that estimate uses no spin lower bound. Thus the outer speed is $`O(2^{C B_i}+b^{-1/2})`$ in every close episode. The inner speed enters $`\dot R`$ only as a product with the gap divided by $`R`$, with the same bound by energy. Away from close episodes the speed bound is immediate. Integrate to get (AG3). It follows that $`m(s) R(s)`$ on the remaining tail is at most $`C(1+H)2^{C B_i}\sqrt\delta`$. Thus both outputs may be approximated by zero there with $`|\log\delta|=O(n+B_i+\log(2+H))`$.

At the stop boundary itself one can use either prescription within the desired error by reserving a factor of four in the bounds and using the clock collar of AA. More explicitly, include the stop only when the query is certainly later, and on its overlap use the endpoint value or zero. Earlier times in the collar are within the chosen readout tolerance of the endpoint in positions and radius, and hence also in the running minimum. The same clock rule with a local extension margin works at a requested horizon. This proves the first assertion. A positive record can be certified by sufficiently accurate approximations. A report that it is smaller than a tolerance cannot certify its exact vanishing.

## When the radius has only one minimum

If $`E\ge0`$, $`D=\dot I/2`$ is continuous through every binary and

```math
                        \dot D=2E+U\ge\kappa/R .                 \tag{AG4}
```

If $`D(0)\ge0`$ the minimum is at zero. Otherwise follow the strictly decreasing radius until $`D=0`$ or total collision. An ordinary complete future must reach $`D=0`$ because (AG4) gives a positive lower rate on the decreasing portion. On the descending segment, for any $`s`$ there,

```math
 t_*-s\ \le\ \min\left\{\frac{-D(s)R(s)}{\kappa},
                              \frac{R(s)^{3/2}}{\sqrt\kappa}\right\}.
                                                               \tag{AG5}
```

Indeed $`D`$ remains nonpositive to the minimum and increases at rate at least $`\kappa/R(s)`$. Integrate once for the first bound. For the second integrate $`-2D`$ using $`-D(t)\ge(t_*-t)\kappa/R(s)`$ for $`s\le t<t_*`$. This uses no velocity at a triple endpoint. In particular a dyadic upper horizon for the search has $`O(B_i)`$ bits.

At large-step boundaries continue while $`D`$ is strictly negative and $`R`$ exceeds the stopping scale. If $`R\le\delta`$ with $`D<0`$, return a minimum within $`[0,\delta]`$ and use (AG5) for time. On the remaining incoming tail, positions differ from the affine center at the stopping time by at most $`C\delta+|\dot q_{\rm cm}|\delta^{3/2}/\sqrt\kappa`$. Choose $`|\log\delta|=O(n+B_i)`$ sufficiently large. If $`D`$ crosses zero inside the last step, bracket the crossing by monotonicity, first in any integer cycle number and then in the real phase. $`D`$ is analytic there by the formula in AE. If a comparison of $`D`$ is too close to decide, take the point being tested. Its time error is at most $`|D| R_{\max}/\kappa`$ by (AG4), where a valid maximum on the computed prefix is $`2^{O(n+B_i)}`$ by (AA2). This bound also works at the initial point when the answer could be time zero, and if the tested point might precede the true minimum, since the remaining descending radii are no larger.

For the position readout one can reserve an extension interval when $`D`$ is tested near zero at the end of the last step. Its guaranteed physical duration is at least $`2^{-O(n+B_i)}`$. Equivalently, take a further short piece of that length for the sole purpose of the comparison near an end. For sufficiently small indeterminate tolerance the minimum must be in that regular prefix. The cubic clock estimate then bounds the position error, even when the minimum coincides exactly with a binary. Thus $`O(n+B_i)`$ internal readout bits suffice, and (AF1) gives the same order of input places. If the initial radius is itself extremely small one can instead use (AG5) or the initial minimum directly. For a uniform stopped query, a time in the overlap of the output bracket and the computed prefix is handled by the same estimates. This proves the second assertion.

## A guaranteed terminal leg at negative energy

Choose a lower bound $`s_0>0`$ of size $`2^{-O(B_i)}`$ for the time needed to reach half the initial radius. For example keep the positions within a sufficiently small fixed fraction of the smallest initial gap, using the initial speeds and the acceleration bound at half that gap. This also prevents the radius from halving. Choose

```math
  \delta<\min(R(0)/2,\kappa/(4H_0),1),\qquad
               2\delta^{3/2}/(3\sqrt{\kappa}) < s_0/2 .
```

For $`A=\kappa/H_0`$, $`x\le\delta`$, the integral in (N1) satisfies $`F_A(x)\le 2x^{3/2}/(3\sqrt\kappa)`$ by $`A-x\ge A/2`$. A first small sample at time $`s`$ cannot be followed by any increase before the promised collision. Otherwise (N2) forces $`T\ge s+P-F_A(x)>P`$. On the final descent Theorem N gives $`T-s\le2x^{3/2}/(3\sqrt\kappa)`$. Shrink $`\delta`$ further for the desired time and position errors exactly as in the preceding calculation. Its bit length remains linear in the stated sum.

Run the radius test until it stops. The promise guarantees a stop before $`T`$. There is no need to calculate a transcendental deadline equality. A dyadic upper bound for $`P`$ within a constant factor has $`\Gamma=O(1)`$ since $`E_-\le H_0`$. This proves the last assertion. $`\square`$
