# Deciding collapse by a deadline

[Subject index](README.md#earlier-lineups-and-exact-decisions) · [Reader’s guide](../ResearchMap.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

<details>
<summary>Definitions and results used below</summary>

* [M · Deciding eventual collapse](negative_decision.md)

</details>

The all-future decision at negative energy allows indefinitely many returns. A finite deadline permits a sharper result. We count binary **questions** about the input stream that have a yes or no answer. Each is a test for whether an entire binary sequence contains a one, denoted $`\mathrm{LPO}`$. This accounting is separate from the arithmetic work of following an orbit.

**Theorem N.** Let $`E\ge-H`$, $`H>0`$, and put

```math
             A=\kappa/H,\qquad P=\frac{\pi\kappa}{\sqrt2 H^{3/2}} .
```

For a deadline $`0<B\le NP`$ with $`N`$ a given positive integer, the following upper bounds use questions prepared **in parallel** from the input.

* Given that total collision occurs by $`B`$, $`N-1`$ questions suffice to compute its time and the continuous position history through it.
* Without that promise, $`N`$ questions suffice to return either that result or a statement of survival strictly past $`B`$ with the position history through $`B`$.

For the normalized deadlines $`B=NP`$, these numbers of questions are optimal over the allowed inputs. For $`1\le N\le10`$ the lower bound can already use the fixed masses $`1,1,1/8`$, $`G=1`$, energy $`-1`$, and a sufficiently small fixed noncollinear rational starting placement. For larger $`N`$ the proof uses the small-apex-mass connection theorem of Simó and Martínez. The explicit $`1/8`$ calculation is independent of the general small-mass result.

The scale $`P`$ is the full time of an equilateral homothety from ejection to collapse at energy $`-H`$. In particular with the promise $`T\le P`$, where $`T`$ is the first total-collision time, **no decision question at all is needed**.

## Why a missed collapse costs at least one period in the limit

With $`r=\sqrt I`$, the virial inequality is

```math
                         \ddot I\ge -4H+2\kappa/r .
```

Suppose an orbit with finite $`T`$ has $`r(t)=x<A/2`$. If the remaining orbit has any increase in $`r`$, its maximum on $`[t,T]`$ is at least $`A`$. Indeed the final descent to zero starts at an interior maximum $`R_1`$ after an increase. Close enough to the end $`\ddot I>0`$ and $`\dot I<0`$, so there is a last zero of $`\dot I`$ before this final descent. Integrating the inequality multiplied by the negative $`\dot I`$ on the descent gives

```math
              \dot I^2\le 8H(R_1-r)(R_1+r-A).
```

Let $`r\to0`$ to obtain $`R_1\ge A`$. The same integration is valid across binaries by continuity of $`\dot I`$ and local integrability of $`\ddot I`$. In particular the global maximum $`R`$ after $`t`$ is interior. On the way to it, at any point where $`\dot I>0`$ use the next zero of $`\dot I`$ to get the analogous speed bound for ascent. After it, at any point with $`\dot I<0`$ use the preceding zero. Replacing each such peak by $`R`$ preserves the upper bound because the quadratic in the peak is convex, zero at the current radius, and nonnegative at $`R\ge A`$. Hence the time spent on the two legs is at least

```math
 T-t\ge 2F_R(R)-F_R(x),\qquad
 F_R(y)=\frac{1}{\sqrt{2H}}\int_0^y
                     \frac{r\,dr}{\sqrt{(R-r)(R+r-A)}} .
 \tag{N1}
```

In this use of positive and negative variations, any motion the other way only adds to the required time. One can first truncate the integrand near the endpoints and then take the limit.

For $`R\ge A`$ we have $`F_R(x)\le F_A(x)`$. Also

```math
   \sqrt{2H}\, F_R(R)=\sqrt{R(R-A)}
                  +A\arcsin\sqrt{\frac{R}{2R-A}} .
```

The derivative of the right side for $`R>A`$ is $`2\sqrt{R(R-A)}/(2R-A)>0`$. The value at $`A`$ gives $`2F_A(A)=P`$. Thus an orbit which grows again before it collapses must pay

```math
                       T-t\ \ge\ P-F_A(x).
 \tag{N2}
```

Here $`F_A(x)=O(x^{3/2})`$ as $`x\downarrow0`$. If $`r`$ never increases and $`x< A/4`$, then $`\ddot I\ge\kappa/r`$ for the remainder and $`T-t\le 2 x^{3/2}/(3\sqrt{\kappa})`$.

In particular if initial data converge to a state collapsing at $`T_0`$ and the new first collision times tend to a different finite $`T_1`$, then $`T_1\ge T_0+P`$ for fixed parameters and energy bound. Take ordinary reference times tending up to $`T_0`$. Finite-prefix continuity gives $`T_1\ge T_0`$. Apply the two alternatives at these times, and then take the limit. The same conclusion holds with the limiting period under convergent positive masses and gravity. At nonnegative energy one can take $`H`$ arbitrarily small.

## Computing the answer from a narrow time window

Suppose $`T`$ is promised in $`[a,b]`$ with $`b-a<P`$. Search along the regularized flow for a sample $`t<T`$ with $`r(t)=x<A/4`$ and $`b-t<P-F_A(x)`$. Use only strict enclosures. This succeeds eventually, since $`t`$ approaches $`T`$ and $`x`$ tends to zero. By (N2) the remaining orbit never increases in radius. The shrinking upper bound from the preceding paragraph gives $`T`$ to any requested accuracy. In the center frame the remaining positions have norm at most $`x/\sqrt{m_i}`$ for each body. Combined with the ordinary finite-prefix algorithm, this computes the whole incoming position curve, including the endpoint. A moving center is restored by its affine drift. For example one can output the curve on $`[0,1]`$ with time scaled by the computed $`T`$. When a query overlaps the last prefix sample, use the small tail and an overlapping short prefix segment there.

Compute a positive rational lower bound $`t_0<\min(B,T)`$ by any sufficiently short regular prefix. Divide $`[t_0,B]`$ into $`N`$ equal subintervals. Their common length is strictly below $`P`$. At each dividing point $`b_i`$ the statement $`T>b_i`$ is semidecidable by a clock that has passed $`b_i`$. One all-zero test on that semidecision answers it exactly, including equality. Under the promise, use the $`N-1`$ interior questions. Otherwise also ask about $`B`$. In the survival case an ordinary compact prefix through $`B`$ suffices. In the collision case choose the interval ending at the first point not exceeded by $`T`$. This proves the upper bounds.

## A second route through the Euler orbit

There is a useful refinement of the return lemma in Theorem M. For the same isosceles masses let $`P_E=\pi V(0)/(\sqrt2 |h|^{3/2})`$. At any crossing with time $`T_c`$ there are other crossings converging to it with times tending to

```math
                               T_c+P_E .
 \tag{N3}
```

Use the same forward side $`R\to A`$. For the backward target we can go directly from $`B`$ to $`R`$ on the boundary. To see this, the $`Q`$ branch directed inward from $`L`$ has $`v>\ell`$ in $`|\theta|<L`$. It cannot leave this sector, and therefore tends to $`A`$ by monotonicity. Reverse it to obtain $`B\to R`$.

Near $`R`$, the local stable surface meets the boundary transversely. Its stable space contains one radial direction, as well as the stable direction on the boundary. A small transverse section of the boundary connection near $`R`$ therefore cuts this surface in a curve across $`r=0`$, with a positive-radius side. Follow that side backward along the connection into a neighborhood of $`B`$. Its radius there tends to zero, while the angular vector tends to a nonzero point on the boundary connection. The backward spiral of the return lemma follows exactly as before. Intersect the two spirals by the strip argument. This construction uses just the excursion along $`A\to B`$.

For (N3) it is important that the physical times of the little pieces near the boundary go to zero. In fixed small neighborhoods of $`R,A,B`$ the absolute logarithmic radial rate in the local time $`\tau`$ is bounded below by a positive constant and radius is monotone. The physical time below radius $`\rho`$ on such a passage is at most $`C\rho^{3/2}`$ by integration. Finite regularized segments shadowing the boundary connections have radii tending uniformly to zero and bounded integrals of the clock factor $`\chi`$. The other ordinary compact pieces converge to the original motion and the Euler homothety cut off at small radius on each side. First take the limit of the parameters and then send $`\rho`$ to zero. The Euler passage contributes its full radial period $`P_E`$ and the terminal stable segment contributes zero in this limit. This proves (N3). It also permits an effective search for a child with time increment within any prescribed open interval containing $`P_E`$. Use the signed brackets of Theorem M, requiring the elapsed physical clock at entrance to the local stable patch to be above the lower target and that clock plus the uniform remaining-time bound on the graph to be below the upper target. Both strict tests hold sufficiently late near the selected crossing.

## Sharpness of the number of questions

For $`G=1`$ take $`h=-H`$ and choose the isosceles masses so that $`R\to A`$ exists, the Euler shape spirals, and $`(N-1)P_E<NP`$. At $`a=1/8`$,

```math
                P_E/P=\frac{(1+4a)\sqrt{2+a}}
                            {\sqrt2(1+2a)^{3/2}}<1.107 .
```

This suffices through $`N=10`$. For general fixed $`N`$ the ratio tends to 1 as $`a\downarrow0`$. Use [Simó and Martínez, Proposition 1.1(ii)](https://doi.org/10.1007/BF01238762), which provides the connection on a positive interval of sufficiently small masses. Only existence of such an interval is used. One may fix a rational mass in it. The lower bound concerns each fixed $`N`$. No numerical critical mass value from that proposition is required.

Start at an inward equilateral homothety as in Theorem M, sufficiently close to the collision that $`T_0+(N-1)(P_E+\epsilon)<NP`$ for some $`\epsilon>0`$. Encode any $`N-1`$ parallel all-zero questions by a stream that marks the first one seen in each of the $`N-1`$ streams. Serialize simultaneous marks. Use one child from (N3) per mark with increment in $`(P_E-\epsilon,P_E+\epsilon)`$, choosing $`\epsilon<P_E/2`$. All results are within the deadline. From the returned time and the input streams recover the exact number of marks by the separated-time comparisons of Theorem M. Once this many distinct streams have shown a one, every other stream is all zero. This proves the promised lower bound.

Without the promise encode $`N`$ questions. On a last, $`N`$-th, mark take enough successive children in the arbitrarily small displacement neighborhood to exceed $`NP`$. A survival answer is then equivalent to all $`N`$ streams having a one. Otherwise decode the first at most $`N-1`$ marks as before. This proves the second lower bound.

For clarity, $`k`$ parallel all-zero questions cannot be solved uniformly with fewer than $`k`$ parallel questions. Each proposed answer bit of a bank of $`j`$ questions can change at most once from the all-zero default as longer input prefixes reveal a one. For a precise continuity argument start at all-zero streams. At any stage preserve finite prefixes fixing all the positive answers already witnessed in the bank, and fixing the postprocessor's discrete answer on the present input with the present bank replies. In a still-unmarked original stream insert a one beyond these prefixes. The true output changes. At least one previously negative bank reply must become positive. Iterating forces $`j\ge k`$. This proves sharpness. $`\square`$
