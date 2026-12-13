# An exact experiment with 36 observations

[Subject index](README.md#uncertainty-and-probability) · [Reader’s guide](../Uncertainty.md) · [Lean coverage](../ProofIndex.md) · [Example check](../../checks/research/verify_observation_clock.py)

**Research draft.** The full argument has not been verified in Lean.

<details>
<summary>Definitions and results used below</summary>

* [CJ · A hard counting problem in a short time interval](visit_counting.md)

</details>

Here is a reproducible version of the distinction between a snapshot and a visit. A fast pair is already present at the start. A small change in its initial speed shifts its final phase through many revolutions. One photograph can be analyzed by summing many equal phase intervals together. Combining repeated observations can reveal an integer whose remainders satisfy a system of Boolean constraints.

We keep the force of the third body throughout. The example gives a separate reduction with **variable initial scales**, for which the error bounds can be tested directly. The fixed-compact-input assertion of Theorem CJ needs the additional argument producing the fast pair from an ordinary bounded incoming family. No calculation in this section checks that passage or implements the general integration algorithm of CG.

**Proposed result CK.** For $`G=1`$, masses $`(1,1,10)`$ and the independent rational input intervals below, one autonomous polynomial in the positions of degree at most 72 gives

```math
  3.5413688179009\cdot10^{-16}
    <\Pr(\text{no visit in }[0,3])<
  3.5413688179032\cdot10^{-16}.
                                                               \tag{CK1}
```

The visit can mean either negativity or vanishing of the polynomial. The complement probability recovers exactly nine satisfying assignments of a five-variable formula. An equivalent calculation to this precision uses 36 separate observation times. For a second law with $`2^{64}`$ possible unit intervals of phase variation, the probability of a specified sector at one observation differs from

```math
                      \frac14-\frac{15}{1024\,(2^{64})^2}         \tag{CK2}
```

by less than $`10^{-54}`$. This second calculation needs no loop over those intervals. All motions used are ordinary on the full physical interval. The parameters are extreme. They are a test of the mathematical model of point masses.

The [implementation](../../checks/src/observation_clock.py) uses rational operations, including a [Machin formula](../../checks/src/real_bounds.py) with alternating series bounds for $`\pi`$. The [verification](../../checks/research/verify_observation_clock.py) includes direct truth tables, rejected controls and independent short integrations of the three Newton accelerations.

## Physical initial conditions

Let $`m=(1,a,b)`$ with $`a+b=11`$, $`a,b`$ positive integers. Take $`L=2^{192}`$ for the main example and put

```math
           d=11/L^2,\quad D=1/d,\quad H=L^3/11,\quad
           N=M\lfloor H/(3M)\rfloor.
```

Here $`H`$ is a clock **rate**. Physical time ends at 3. Use $`M=15015`$ for (CK1). Denote by $`s`$ a uniform coordinate on $`[-1/2,M-1/2]`$. Start from the following physical rows:

```math
\begin{array}{c|cc|cc}
 i&q_{i,1}&q_{i,2}&\dot q_{i,1}&\dot q_{i,2}\\ \hline
 0&0&11/12&1&11L/6\\ 1&-bd/11&-1/12&1&-L(1/6+b/11)\\ 2& ad/11&-1/12&1& L(a/11-1/6)-Ls/(3N)
\end{array}                                                     \tag{CK3}
```

Vary all eleven entries other than the last by independent uniform errors of radius $`L^{-10}`$. Thus no initial coordinate in the experiment needs exact knowledge of a real velocity given as a limit. For (CK2) take $`M=2^{64}`$ and the indicated nonuniform density below for $`s`$.

Use length $`d`$, speed $`L`$, and time parameter $`\tau=Ht`$. Write $`x=(q_2-q_1)/d`$, $`y=(q_0-(a q_1+b q_2)/11)/d`$, $`P=x'`$, with primes in $`\tau`$. The normalized inner equation is

```math
                       x''=-x/|x|^3+f .
```

The differential force $`f`$ comes from body 0. Write $`Y=|y|`$. For $`|x|\le2`$ and $`Y\ge D/2+\tau`$, $`D\ge1000`$, direct subtraction of the two accelerations gives

```math
       |f|\le\frac{4}{11(Y-2)^3}\le\frac{1}{(D/3+\tau)^3},
       \qquad |y''|\le\frac{12}{11(Y-2)^2}.
```

Use the derivative bound $`2/|z|^3`$ of $`z/|z|^3`$ on the segment. Thus the integrated force bounds are $`F_0=5/D^2`$ and $`4/D`$, respectively. The initial vertical component of $`y`$ is at least $`3D/4`$ and its derivative at least $`7/4`$ by the interval tests. The second bound therefore strictly preserves the assumed lower growth of $`Y`$.

Let $`h=-s/(3N)`$, $`u=M/(3N)`$. Use a common interval bound $`e`$ on $`|x(0)-(1,0)|`$ and $`|P(0)-(0,1+h)|`$. In testing the last velocity component match the low endpoint with $`s=M-1/2`$ and the high with $`s=-1/2`$, checking the exact width. This keeps the dependence on $`s`$. Let $`c(t)`$ be the horizontal center of mass and $`E_c=|c(0)|+3|\dot c(0)-1|`$ with interval upper bounds. Center motion is free and $`|c(t)-t|\le E_c`$.

## An unwrapped bound valid through all the turns

Let $`r=|x|`$, $`n=x/r`$, $`l=x_1P_2-x_2P_1`$, $`\mathbf A=l(P_2,-P_1)-n`$. Initially $`|l-1-h|\le4e`$ and $`|\mathbf A|\le16(u+e)`$ by substitution. On the tentative bounds $`1/2\le r\le2`$, $`|P|\le3`$,

```math
            |l'|\le2|f|,\quad
                 |\mathbf A'|\le3r|P||f|\le18|f| .
```

Indeed the central acceleration cancels in the derivative of $`\mathbf A`$, and $`|l|\le r|P|`$. Define

```math
 W=4e+2F_0,\quad v=u+W,\quad A=16(u+e)+18F_0 .
```

Then $`|l-1-h|\le W`$, $`|l-1|\le v`$, $`|\mathbf A|\le A`$. Require $`v,A\le1/100`$. Since $`r=l^2/(1+\mathbf A\cdot n)`$ and $`|P|=|\mathbf A+n|/l`$, both tentative bounds improve strictly. Continuation, including the exterior estimate, proves these inequalities throughout. In particular $`|r-1|\le R`$ where

```math
              R=\max\left(\frac{(1+v)^2}{1-A}-1,\ 1-\frac{(1-v)^2}{1+A}\right).
```

The physical gaps all exceed or equal $`d(1-R)`$.

Choose the unwrapped angle $`\theta`$ of $`n`$ with $`|\theta(0)|\le2e`$. It satisfies $`\theta'=(1+\mathbf A\cdot n)^2/l^3`$. Taylor's theorem on $`[0.99,1.01]`$ gives

```math
 \begin{aligned}
       |\theta'-1|&\le B=4(v+A),\\ |\theta'-(1-3h)-2\mathbf A\cdot n|&\le J
                              =3W+7v^2+8vA+2A^2 .
 \end{aligned}
```

Integrating the linear eccentricity term by absolute values would lose the accuracy. For $`n_\perp=(-n_2,n_1)`$, use $`n_\perp'=-\theta'n`$ and integrate by parts:

```math
 \left|\int_0^\tau\mathbf A\cdot n\,du'\right|
                     \le 2A+18F_0+3H BA,\qquad 0\le\tau\le3H .
```

Here the discrepancy between $`\theta'`$ and one contributes the last term. With $`\pi_-\le\pi\le\pi_+`$ define

```math
 \begin{split}
    E_\theta&=2e+3HJ+2(2A+18F_0+3HBA),\\ E_x&=E_\theta+R+2H(\pi_+-\pi_-),\\ Z(t,s)&=\frac{Ht}{2\pi_-}(1+s/N),\qquad
    e_*(z)=(\cos(2\pi z),\sin(2\pi z)).
 \end{split}                                                     \tag{CK4}
```

This proves $`|\theta-\tau(1+s/N)|\le E_\theta`$ and $`|x(t)-e_*(Z(t,s))|\le E_x`$ uniformly. The $`\pi`$ term covers the entire unreduced angle. To read an individual vector the code reduces the rational $`Z`$ by the nearest integer and encloses sine and cosine at the small argument with Taylor remainders. At the scale of (CK1) the reference phase at the first photograph is $`N>7\cdot10^{171}`$ turns. The error bound applies even though the duration of a single turn is tiny in the original time.

## A single photograph

At $`t_0=2\pi_-N/H`$ the reference in (CK4) has phase $`N+s`$. Test $`x_1>|x_2|`$. For the unit circle this is exactly $`|s-k|<1/8`$ for some integer $`k`$. A decision change is confined to within $`E_x`$ in phase of one of these two boundaries per turn. In fact, away from the boundaries on either side the absolute margin $`|x_1-|x_2||`$ on the unit circle is at least $`4`$ times the nearest boundary distance in turns up to distance $`1/4`$, by the sine bound. Beyond that it is at least one. The vector error changes the test value by at most $`2E_x`$.

On the same $`s`$ interval give $`s`$ density $`3(1+((s+1/2)/M)^2)/(4M)`$. This integrates to one and is bounded by $`3/(2M)`$. Thus the probability differs by at most $`6E_x`$ from

```math
 \sum_{k=0}^{M-1}\int_{k-1/8}^{k+1/8}
     \frac{3}{4M}\left(1+\frac{(s+1/2)^2}{M^2}\right)ds
                         =\frac14-\frac{15}{1024 M^2}.           \tag{CK5}
```

The code uses sums of the first two powers instead of visiting the turns. With $`M=2^{64}`$ its enclosing interval has width below $`1.9\cdot10^{-54}`$. The correction to $`1/4`$ exceeds $`4.3\cdot10^{-41}`$. Three smaller values of $`M`$ also permit direct rational integration interval by interval.

### A weight unbounded at an endpoint

A second test of summation uses the normalized integrable density $`1/(2\sqrt{M(s+1/2)})`$ on the same interval, assigning an arbitrary value at the left endpoint. The ideal sector probability is now the nonpolynomial sum

```math
   \sum_{k=0}^{M-1}
      \left(\sqrt{(k+5/8)/M}-\sqrt{(k+3/8)/M}\right).
```

Every uncertain boundary arc has $`s+1/2\ge1/4`$ when $`E_x<1/8`$. Its density is at most $`1/\sqrt M`$. Thus the total possible discrepancy is at most $`4\sqrt M E_x`$.

Take $`M`$ a power of two and handle the first term directly. In each band $`n=2^j\le k<2n`$ write $`k=2n-1-i`$. Both roots have the form $`\sqrt{2n/M}\sqrt{1-z}`$, with $`z=(8i+c)/(16n)`$ for $`c=3,5`$. Here $`0\le z\le1/2`$. The coefficient of $`z^h`$ for $`h\ge1`$ in the last square root is $`-2\binom{2h-2}{h-1}/(h4^h)`$, of magnitude at most one. Truncating after degree $`m`$ costs at most $`2M2^{-m}`$ across the sum. Compute the integer differences of powers

```math
 D_h(n)=\sum_{i=0}^{n-1}\left((8i+5)^h-(8i+3)^h\right)
```

from $`D_h(1)=5^h-3^h`$ by doubling. Add to $`D_h(n)`$ the binomial expansion of the shifted half using the same moments and shift $`8n`$. This takes $`O(m^2\log M)`$ integer operations on numbers of polynomial bit length. Square roots in the outer factors use outward dyadic enclosures.

For $`M=2^{64}`$ the resulting physical probability is in

```math
 \begin{aligned}
 (&0.24999999998275944172759433479910815640879637,\\ &0.24999999998275944172759433479910815640879639).
 \end{aligned}
```

At $`L=2^{192}`$ the enclosing width is below $`5.5\cdot10^{-45}`$ with $`m=224`$ and $`248`$. A check at $`L=2^{224}`$ and $`m=240`$ gives an overlapping interval for that different physical scale. At $`M=1,8,32`$ direct sums with independent square root intervals are included in the computed bounds.

## A visit chosen by a Boolean formula

Take five variables with primes $`3,5,7,11,13`$, whose product is $`M=15015`$. Each row below is an OR of the indicated literals, with a negative number indicating negation. Require every row.

```math
          (1,-2,3),\quad(-1,4),\quad(2,5),\quad
              (-3,4,-5),\quad(-4,1,5),\quad(-1,-2,-3).
```

Construct the forbidden residues $`(P,r_0)`$ as in CJ. For each, schedule the time

```math
        t_i=\frac{2\pi_-}{H}\big(N+(N-r_0)/P\big).
```

There are 35 such times, plus $`t_0`$. Use $`\sigma=M^{-3}`$. At $`t_0`$ test the exterior of the ball centered at $`(1,0)`$ of radius $`2\pi_-\sigma`$ on the scaled difference $`x`$. At each other time test the interior of the ball with the same center and radius $`\sqrt\sigma`$. Thus the only changing data for these subsequent observations are **the observation times**. As in CJ write the corresponding signed squared-distance tests as $`B_i<0`$.

For the autonomous version use (CJ7) with $`\eta=H^{-2}`$ and $`\lambda=\eta^2/(100(m+1))`$ for $`m`$ total readings. The times are in $`(2,2.9)`$ and separated by more than $`3\eta`$. Since $`|B_i|<16`$ by the position bounds, the proof of (CJ7) applies. At $`|c-t_i|\le\eta`$ the total allowed error in approximating $`x`$ by the reference circle at the scheduled time is

```math
                      \Delta= E_x+3H(\eta+E_c) .
```

Indeed $`|P|<3`$ and the center discrepancy is bounded. Each time level is actually crossed. For (CK1) the exact check gives $`\Delta<1.6\cdot10^{-55}`$ and all physical gaps exceed $`2.7\cdot10^{-115}`$.

The probability calculation now uses the times alone, without knowing the clauses. For the first test the potentially allowed $`s`$ lie within $`w_+=\sigma+\sigma^2`$ of an integer, and all those within $`w_-=\sigma-\sigma^2`$ pass this avoidance test. These inclusions hold with strict margins even for the autonomous observations. Use the chord length $`2\sin(\pi z)`$ for distance $`z`$ in turns to the closest integer. The checked bounds are

```math
   2\pi_+ w_-+\Delta<2\pi_-\sigma
    <2\big(\pi_-w_+-(\pi_-w_+)^3/6\big)-\Delta .
```

For each $`k=0,\ldots,M-1`$ evaluate the rational distance to the nearest integer of

```math
                                (N+k)t_i/t_0 .
```

If at most $`3w_+`$, then for the entire possible interval about $`k`$ the additional phase discrepancy is at most $`2w_+`$. The actual distance from the ball center is at most $`35 w_++\Delta<\sqrt\sigma`$, so there is a visit. If the rational distance is at least $`1/(2M)`$, the actual distance is at least $`4(1/(2M)-2w_+)-\Delta>\sqrt\sigma`$. Such a reading cannot cause a visit on that interval. These comparisons use $`4z\le 2\sin(\pi z)\le 7z`$ on $`[0,1/2]`$. Any unresolved comparison stops the certificate. For the autonomous polynomial the strict inside tests force negativity at the time levels and strict outside tests exclude even a zero in their neighborhoods. All trajectories start where the polynomial is positive.

The 194677 comparisons needed up to first exclusion in each interval leave precisely

```math
             1716,\ 4005,\ 4291,\ 6930,\ 8295,\ 9010,\ 10011,\ 12376,\ 13300 .
```

Hence the probability is between $`18 w_-/M`$ and $`18 w_+/M`$. This proves (CK1). Even upon outward rounding to the grid $`2^{-80}`$, the lower and upper numerators are $`428125220`$ and $`428125221`$. Multiplication by $`M/(2\sigma)`$ and nearest-integer rounding give 9 throughout. Direct evaluation of the original clauses at all 32 assignments agrees, including the identities of the nine solutions. Computing this finite check by examining all $`M`$ candidates can take exponential work in the formula length. Only constructing the observations needs to be efficient for the reduction.

## A separate variable-scale reduction

This construction works with $`M`$ the product of any list of distinct odd primes as in CJ, padding if necessary so $`M\ge105`$. Choose a power of two $`L`$ with $`2^{64}M^9\le L<2^{65}M^9`$, or larger with polynomial bit length. The defining data (CK3) still have polynomial bit length. We record coarse bounds showing that all comparisons hold, independently of the numerical trial.

The Machin approximation at $`6\,\mathrm{bitlength}(L)+32`$ fractional bits has width less than $`L^{-6}`$ by the alternating tails. We have $`N\ge H/4`$, $`e\le4 L^{-8}`$, $`E_c\le4L^{-10}`$, $`F_0=605/L^4`$, $`W\le1300/L^4`$, $`v\le25M/L^3`$ and $`A\le400M/L^3`$. Inserting these in (CK4) gives $`\Delta\le 2^{23}/L<\sigma^2/100`$, using $`M^2\le L`$. These bounds imply the displayed chord inequalities. In particular $`w_+\le1.01\sigma`$, $`36\sigma<\sqrt\sigma`$, and $`4(1/(2M)-2w_+)-\Delta>\sqrt\sigma`$. Since $`N`$ is between $`H/3-M`$ and $`H/3`$, the times stay between 2 and 2.9. Distinct normalized times $`Ht_i/(2\pi_-)`$ differ by at least $`1/M^2`$ by their denominators. Repeated times can be merged. At $`s=k`$ the phase modulo one is

```math
                     (k-r_0)/P-kr_0/(NP) \pmod{1}.
```

The correction is below $`M/N<\sigma`$. This gives the two comparison cases and the same recovery with $`O(\log M)`$ bits of absolute accuracy. Thus the visit reduction with variable physical scales follows directly from the force bounds above for any fixed positive integer $`a,b`$ with $`a+b=11`$. It uses neither the unstable branch nor an escape search. If initial speeds and inverse initial gaps must have fixed upper bounds, the construction of Theorem CJ supplies the additional argument.

## Independent checks and limits

The verifier uses different procedures to produce the observation list, classify its phase intervals, and test the Boolean assignments. With both $`(1,1,10)`$ and $`(1,2,9)`$ represented in the checks, the five main runs give 9, 32, 0, 1 and 9 solutions. Another 64 tests use all sign combinations of a three-variable clause and every subset of three positive unit clauses. The check also rejects insufficient precision, overlapping reading neighborhoods, an incorrect velocity width and loss of the outward-motion hypothesis. It directly checks the trigonometric readout at the surviving interval centers and at a rejected center.

A separate prefix integration uses relative differences of the three Cartesian accelerations with three evolving reciprocal gaps. Use the central values of the eleven small intervals and $`s=3433/2`$. For $`L=2^{20}`$ and $`2^{192}`$ the computation uses 400 fractional bits, 128 cells at order 70 and 160 cells at order 80, through $`\tau=16`$. At each of the 16 positive integer times in these units both coordinate enclosures lie within the analytic readouts. The terminal intervals from the two meshes overlap in all eleven state components. This is a check of the short motion, about two and a half turns. The full time result follows from the uniform inequalities.
