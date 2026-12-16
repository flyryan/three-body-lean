# Unknown masses at a changing collapse

[Subject index](README.md#reading-the-motion-from-its-size) · [Reader’s guide](../SizeRecords.md) · [Lean coverage](../ProofIndex.md) · [Example check](../../checks/research/verify_collapse_inertia.py)

**Research draft.** The full argument has not been verified in Lean.

<details>
<summary>Definitions and results used below</summary>

* [Y · Size histories that end in total collision](collapse_inertia.md)

</details>

**Theorem Z.** Supply only $`G>0`$ and the exact centered mass-weighted size record $`I(t)`$ in known units. If one ordinary realization reaches total collision and changes shape, then the record determines **all three positive masses** and the relative motion among all ordinary realizations. The ambiguities are simultaneous relabeling, a common orthogonal map, translation and boost. Energy, spin, order of the bodies, and any symmetry assumptions on the masses are unnecessary. Earlier regularized binaries are permitted. A fixed shape at total collision is precisely the obstruction to this conclusion within the total-collision class.

**Sharp local version.** Align the total-collision times to zero and read outwards. Write $`\tau`$ for elapsed physical time from the singularity. If at least one ejection changes shape and

```math
       I_1(\tau)-I_2(\tau)=o(\tau^{(4+2p)/3}),
```

then the same identification holds. The optimal uniform choices are

```math
 p_{\rm all}=\frac{3(\sqrt{137}-1)}4,\qquad
 p_{\rm triangle}=\frac{7(\sqrt{2977}-13)}{52}
```

for all ejections and for noncollinear ejections respectively. The corresponding powers of physical time are approximately $`6.686`$ and $`5.063`$. No smaller exponent works uniformly in either statement, even with the same masses in each pair being compared. These are orders at the singularity. A term can be an irrational power or can contain logarithms. The number of terms below a fixed power need not be uniformly bounded as a mass tends to zero. No observational noise model is assumed.

We prove the equivalent local comparison with $`J_1(r)-J_2(r)=o(r^p)`$, where $`r=\sqrt I`$ and $`J`$ is defined by (Y1). The conversion to physical time is proved at the end.

We use the coordinates and normalization of [Theorem Y](collapse_inertia.md). Equality of ordinary records already forces the same time and kind of singularity, even for unknown masses. The finite ordinary jet comparison in that theorem also applies with two different constant mass triples. All that remains is to read the masses. We give the argument using just the stated orders in radius.

## Distinguishing the two types of limiting shape

The limiting value $`J_0`$ is directly observable. For a moving line shape, $`J=J_0+2Er+\Delta`$ with $`\Delta`$ positive and of exact order $`r^{2\rho}`$, $`\rho>1`$. For a fixed shape, $`J`$ is exactly affine. We establish the precise moving-line statement below. A noncollinear ejection has $`J_0=\kappa`$. Inspect the first nonzero exponent **other than zero and one** in $`F=J/J_0-1`$.

* With a nonzero slow amplitude $`A`$ and $`2a\ne1`$, this is $`2a`$. When the two rates are equal, use the total nonzero amplitude. When $`A=0`$ and $`B\ne0`$ it is $`2b`$. Thus the smaller rate is recognized by an exponent below $`2a_{\rm eq}`$, the larger by one above, where $`a_{\rm eq}=(\sqrt{13}-1)/4`$ is the common rate for equal masses. The rate determines $`q`$.
* If $`a=1/2`$, $`A\ne0`$, then $`q=1/3`$, $`b=(\sqrt{17}-1)/4`$. When $`X\ne0`$ the first exponent in question is $`3/2`$. When $`X=0`$ and $`B\ne0`$ it is $`2b`$. If $`X=B=0`$, put $`U=A^2>0`$. The coefficient at power two is the one in Theorem Y. If it vanishes, $`H=83U/8`$ and the coefficient at power three is $`-1619150 U^3/4838400<0`$ by that same divided difference against zero.

This last negative sign excludes any confusion with a moving line, whose first contribution beyond the linear term is positive. All other noncollinear changing cases have a nonzero term of exponent at most two. A nonzero linear contribution alone is allowed in all the comparisons. We resolve the possible ambiguity at $`3/2`$ explicitly below. At $`2b`$ for $`q=1/3`$ the only ambiguity is between two histories with that same $`q`$.

## From the exponents to the mass ratios

For unequal eigenvalues it suffices to determine $`q`$, $`X^2`$ and $`Y^2`$. Choose signs by reflection of the coordinate axes. The equation $`(\ell+C)^2=\xi\overline{\ell+C}`$ from (Y3) determines the three noncentral vertices (discard $`\ell+C=0`$). Their barycentric coordinates at zero give the three positive edge weights. The mass opposite edge $`i`$ is proportional to $`1/w_i`$. Finally $`\kappa`$ scales to degree $`5/2`$ under uniform mass scaling. If $`q=Q`$, the masses are already equal. After this recovery, the finite-power comparisons of Theorem Y through power $`p_{\rm triangle}`$ give the amplitudes and energy. The largest exceptional exponent needed there is $`7b`$ at $`q=4/13`$, which equals $`p_{\rm triangle}`$.

First take $`A=0`$, $`B\ne0`$, setting aside the alternatives at $`q=1/3`$ and at first exponent $`3/2`$. The fast square gives $`B^2`$ and (Y7) at $`3b`$ gives $`Y^2`$ unless $`q=4/13`$. Equation (Y3) then gives $`X^2`$. At $`q=4/13`$ use the fast fourth power. Its coefficient divided by $`B^4`$ is

```math
 \frac{3[(1505534620720 b+10469782694124) X^2
             -80732140242 b+89840911131]}{17236071052928}.
```

The slope is positive and $`b`$ irrational, so that energy corrections cannot interfere.

Next take $`A\ne0`$, $`q<Q`$, $`2a\ne1`$. The slow square determines $`A^2`$. At $`3a`$ the coefficient gives $`X^2`$ from (Y7), except when $`3a=1`$ or $`3a=2b`$. No amplitude of higher order can enter at $`3a`$ except that fast square. Use (Y3) to find $`Y^2`$ unless $`q=1/4`$.

* At $`a=1/3`$ the isolated coefficient at $`4a`$ divided by $`A^4`$ is $`(14648801 X^2+306153)/12690432`$. This follows from the coefficient rule of Theorem Y with $`\mu=3`$.
* At $`q=1/4`$ we have $`a=(\sqrt7-1)/4`$, $`b=(\sqrt{19}-1)/4`$, so $`1,a,b`$ are rationally independent. The slow fourth coefficient divided by $`A^4`$ is

```math
 \frac{(17278736a+32001492)X^2+(50325648a+44871012)Y^2
                        -211420a-429567}{17713152}.
```

The positive $`Y^2`$ slope determines the missing coordinate.

The remaining spectral coincidences require care since the mass ratios themselves now vary in the comparison.

## A coincidence between two shape signals

Suppose $`3a=2b`$, $`A\ne0`$. Set $`l=a/2=(\sqrt{337}-5)/52`$, so $`26l^2+5l-3=0`$ and $`q=(4+2l)/13>1/4`$. Orient the first axis to make $`A>0`$ and write $`Z=\sqrt A r^l`$, $`N=B/A^{3/2}`$. Since $`l`$ is irrational, all terms with an energy power are separate. Read the coefficients at degrees 6 to 9 in $`Z`$. They have the form

```math
 \begin{array}{ll}
    f_6=cX+dN^2,& f_7=jYN,\\ f_8=k_0+kX^2+hXN^2,& f_9=YN(pX+tN^2).
 \end{array}                                                        \tag{Z1}
```

Here the constants depend only on $`l`$. For convenient exact sign checks the needed combinations are

```math
\begin{split}
 c&=(494312l+392028)/654264,\quad d=3Q/8,\quad
 j=(18013l+8895)/9243,\\ k&=(31728791413933900l-84365126284122996)/58740701964399936,\\ dp-tc&=(37659911970400l+108768331780599)/229905590613660>0,\\ \frac{hc}{kd}-1&=(8319749057012276l+3077193056474445)/
                                 1146708977363073>1 .
\end{split}
```

They follow directly from the coefficient rule of Theorem Y starting with $`x=Z^2`$, $`y=NZ^3`$, $`\partial_s=lZ\partial_Z`$, energy term zero and orders $`4,\ldots,9`$. Reduce $`l^2`$ by its quadratic and $`Y^2`$ by (Y3). The [verifier](../../checks/research/verify_collapse_inertia.py) checks these identities.

When $`YN\ne0`$, divide $`f_9`$ by $`YN`$ using $`f_7`$ and solve the two independent linear equations from $`f_6,f_9`$ for $`X,N^2`$. Otherwise either $`N=0`$, or $`Y=0`$ and $`|X|`$ is its maximum $`|D|/\sqrt{3-4q}`$. Two candidates both with $`N=0`$ or both with $`Y=0`$ give the same mass ratios by $`f_6`$ or the maximum, respectively. For a mixed comparison let $`T`$ be the first coordinate of the candidate with $`N=0`$. The other has $`|X|`$ maximal. Then $`dN^2=c(T-X)`$ and $`k(T^2-X^2)=hXN^2`$. If $`T\ne X`$ this gives $`T=(hc/(kd)-1)X`$, impossible. Thus the masses are determined also in this case.

## When the slow square looks like energy

Let $`q=1/3`$, $`H=[r]F`$, $`U=A^2`$, $`P=XA^3`$. Brackets mean the coefficient at the indicated power. The fast exponent is irrational. The slow recurrence gives

```math
\begin{split}
 [r^{3/2}]F &=35P/48,\\ [r^2]F &=-3(439P^2/U+8HU-83U^2)/640,\\ [r^{5/2}]F &=-7P(3604P^2/U^2+133H-788U)/2880 .
\end{split}                                                         \tag{Z2}
```

The last two expressions are for $`U>0`$. If $`P\ne0`$ the function $`3604P^2/U^2-788U`$ is strictly decreasing on $`U>0`$, so $`P,U`$ and then $`X^2,Y^2`$ are determined.

We must exclude a different spectrum imitating this $`3/2`$ signal. The only possible such spectrum has a pure fast mode, $`b'=3/4`$, $`q'=3/8`$. Its coefficient at two is zero. Its correction at $`2b'+1`$ is $`-7H/16`$ times the leading shape coefficient. Indeed the term multiplying $`e' r`$ in the linear fast solution relative to its leading term is $`-b'(b'+1)/(2b'+3/2)=-7/16`$ by (Y5). Squaring and using $`2e'=H`$ gives the stated correction. In (Z2) a zero at two forces $`8H=83U-439P^2/U^2`$. Substitution in the required correction gives $`X^2=P^2/U^3=4927/22451`$, whereas (Y3) requires $`X^2\le1/15`$.

If $`P=0`$ but $`B\ne0`$, $`[r^{1+b}]F=C_{21}A^2B`$ distinguishes $`A=0`$ from the case $`A\ne0`$, $`X=0`$, since then $`Y^2=1/3`$. In the first case read $`Y^2`$ from the fast cubic, in the second the masses follow from $`X=0`$. The case $`P=B=0`$, $`A\ne0`$ has $`X=0`$ as well. This exhausts the changing noncollinear shapes.

## Moving line shapes with unknown masses

Here the angular variable and potential are those in the first part of Theorem Y. The unstable graph in $`(\theta,p,k)`$ with $`k=Er`$ is analytic, by the same projection argument as for (Y5). The line $`\theta=\theta_*`$, $`p=0`$ is invariant. Thus on this graph

```math
     \theta_s=(\theta-\theta_*)[\rho+O(|\theta-\theta_*|+|k|)] .
```

The error in brackets is integrable at $`-\infty`$ by the decay estimate of Theorem Y. Unless shape is fixed, $`\theta-\theta_*\sim C_0 r^\rho`$ with $`C_0\ne0`$, and $`\theta_s\sim\rho C_0r^\rho`$. In particular $`J=V_*+2Er+V''(\theta_*)C_0^2 r^{2\rho}(1+o(1))/2`$.

We record an elementary bound for the exponent. Place the three masses $`A,m,B`$ at $`-1,0,x`$ before centering, set $`G=1`$ and use $`x>0`$. Denote the two eigenvalues in this scale by $`\mu,\lambda`$, with $`\mu`$ occupied. The central equation and trace are

```math
\begin{split}
 B(1+3x+3x^2)&=A x^3(x^2+3x+3)+m(x^3-1)(x+1)^2,\\ \mu&=m+A-B(x^{-2}-(x+1)^{-2}),\\ \mu+\lambda&=A+m+(m+B)/x^3+(A+B)/(x+1)^3 .
\end{split}
```

Eliminate $`B`$ to obtain

```math
\begin{split}
 \tfrac12(3x^2+3x+1)(8\mu-\lambda)
 &=\frac{A(x-1)^2(2x^2+5x+2)}{(x+1)^2}\\ &\quad+\frac{m(x^2+4x+2)(2x^3+x^2+2x+2)}{x^2(x+1)}>0 .
\end{split}
```

Consequently $`1<\rho<(\sqrt{137}-1)/4`$ and $`3\rho<p_{\rm all}`$.

Two agreeing moving-line records to this order first have the same energy, limiting potential and exponent. Their $`v^2`$ agree to $`o(r^{3\rho})`$ since $`(\partial_s+1)v^2=2J`$ and $`v`$ is bounded. The same holds for $`\theta_s^2=2(J-Er)/v^2-1`$. Orient the two angular coordinates so the leading signs agree. Dividing by the sum of the angular velocities in $`s`$ gives a difference $`o(r^{2\rho})`$, and integrating from $`-\infty`$ gives the same order for the difference of the angle increments from their limits. The potential derivatives there are $`O(r^\rho)`$. Thus the two angular potentials in their respective increments, now compared at the **same** argument $`z`$, differ by $`o(z^3)`$. In particular their first three derivatives agree.

### Recovering the line masses from the angular curvature and skew

We show that $`V_*,V''`$ and $`|V'''|`$ at an Euler minimum determine all the masses and their ordering up to reversal. Use the preceding normalization $`-1,0,x`$ with $`x\ge1`$, reversing if needed. Set

```math
 t=\lambda/\mu=\tfrac12(V''/V_*-1),\qquad
 f=x^4+2x^3+x^2+2x+1,\quad g=2x^2+3x+2.
```

Thus $`1<t<8`$. Eliminating in the same central equations gives

```math
 \frac BA=x^2\frac{t(x+1)f-2g}{t(x+1)f-2x^3g},
 \qquad
 \frac mA=\frac{x^2[2(x+1)^2g-tf]}{(x+1)[t(x+1)f-2x^3g]} .       \tag{Z3}
```

The numerator factor in $`B/A`$ is positive since $`(x+1)f-2g=(x-1)(x^4+4x^3+7x^2+6x+3)`$, so the common factor in the denominators is positive too.

Put probabilities proportional to $`(Am,Bm/x,AB/(1+x))`$ on the three values $`Z=(x+1,0,1)`$. Let $`\nu_2,\nu_3`$ be their second and third central moments. Then

```math
       \frac{(V'''/(6V_*))^2}{t^3}=\frac{\nu_3^2}{\nu_2^3}.
```

Indeed each signed gap divided by its value at the minimum is $`\cos z+\sigma_i\sin z`$ in angular displacement $`z`$. The long-edge slope is the weighted average of the adjacent ones with weights $`1,x`$, so the three slopes are a nonconstant affine function of $`Z`$. The normalized potential is the mean reciprocal. Its first derivative gives mean slope zero, its second gives mean squared slope $`t`$, and its third gives $`-6`$ times the third moment of the slopes.

Here is an explicit monotonicity check, so no root choice for the mass ratios is needed. Put $`u=(x-1)^2/x`$. Substitution of (Z3) gives

```math
 \frac{\nu_3^2}{\nu_2^3}=\frac{u P^2}{Q R},
 \quad\begin{aligned}
 P&=t(u^3+11u^2+37u+35)+5u^3+55u^2+205u+259,\\ Q&=4u^2+30u+56-t(u^2+6u+7),\\ R&=t^2(u^5+16u^4+98u^3+284u^2+385u+196)\\ &\quad-t(4u^5+58u^4+318u^3+810u^2+938u+392)
              +16u^2+112u+196.
 \end{aligned}                                                     \tag{Z4}
```

Here $`Q=[2(x+1)^2g-tf]/x^2`$, $`R=[t(x+1)f-2g][t(x+1)f-2x^3g]/x^5`$, positive on physical data. The skew vanishes only for $`x=1`$. For $`u>0`$ the reciprocal $`QR/(uP^2)`$ is strictly decreasing on the **whole** positive axis when $`t`$ is fixed in $`(1,8)`$. To see this put

```math
    H=\frac{(P+2uP')QR-uP(QR)'}{4(t-1)^2(u^2+6u+7)} ,
```

where primes denote $`u`$ derivatives. Expanding shows $`H`$ is a concave quadratic in $`t`$, with leading coefficient

```math
 -(3u^6+57u^5+437u^4+1722u^3+3661u^2+3969u+1715)
```

and endpoint values

```math
\begin{split}
 H(0)&=4(2u+7)^2(15u^3+150u^2+490u+518),\\ H(8)&=4u^2(12u^4+186u^3+1078u^2+2779u+2702).
\end{split}
```

Both are positive. This proves the strict derivative sign even across nonphysical intermediate values of $`u`$. We recover $`x`$, then the ratios by (Z3), and finally the scale by $`V_*`$. All derivatives here are angular ones in the unit mass circle.

For $`x\ne1`$ the nonzero third derivative fixes which angular direction is occupied. For $`x=1`$ the two outer masses coincide, and their exchange with line reversal realizes the remaining reflection. With the same oriented angular potential the angular unstable graph and $`C_0`$ give the same motion by the scalar equation above (the difference of two distinct solutions divided by $`r^\rho`$ has a nonzero limit). The radial clock follows as in Theorem Y.

## Realization, optimality and conversion of clocks

A fixed-shape ejection obeys $`(dr/d\tau)^2=2(E+J_0/r)`$. Every positive choice of mass ratios can be uniformly scaled to give exactly this $`J_0`$ at its equilateral shape. Choosing the same radial branch and energy then gives the identical size record.

For the **line lower bound**, take $`(A,m,B)=(1,\delta,1+\delta)`$ with $`\delta>0`$ small. The positive root $`x`$ of the central equation tends to one, and $`t\to8`$ by the trace formula. Thus $`3\rho\to p_{\rm all}`$, while $`V'''\ne0`$. At zero energy take the two sides of the scalar unstable graph with opposite equal leading amplitudes $`C_0`$. Such amplitudes are realized by translating $`s`$ along each branch. In the angular equation the term at order $`2\rho`$ in $`\theta-\theta_*`$ is

```math
        \frac{V''' C_0^2}{4V_*\rho(3\rho+1/2)} .
```

This follows by inverting the scalar linear equation on $`r^{2\rho}`$, since $`v^2-2V_*`$ and $`v_s/v`$ are of order $`r^{2\rho}`$. Consequently the first difference in $`J`$ is at $`3\rho`$, with coefficient
$`2V''' C_0^3[1/6+V''/(4V_*\rho(3\rho+1/2))]\ne0`$. No smaller uniform exponent suffices.

For the **noncollinear lower bound**, take $`q=4/13`$ and

```math
 b=(\sqrt{2977}-13)/52,\qquad
 X^2=\frac{3572035872600b+39951847375080}
                {222878886049625b+1316844885818514}.
```

This lies strictly between $`0.028`$ and $`0.029`$. Equation (Y3) gives $`Y^2>0`$. These are physical parameters. Indeed construct the three vertices as above and assign their affine barycentric weights at zero. Their moment matrix in the basis $`(1,l_1,l_2)`$ is $`\mathop{\mathrm{diag}}\nolimits(1,q,Q)`$ by (Y3) and the product table, since $`\xi\bar C-C^2=D`$. This matrix is positive definite. Testing the three affine functions that are one on a single vertex and zero on the other two proves positivity of each weight. Taking masses proportional to their reciprocals realizes them.

At zero energy take $`A=0`$ and small nonzero opposite values of $`B`$. These are actual ejections. In (Y6) the map from unstable coordinates at a fixed sufficiently negative $`s_0`$ to the two leading amplitudes has invertible derivative $`\mathop{\mathrm{diag}}\nolimits(e^{-as_0},e^{-bs_0})`$ at zero. For instance use the finite normalization in Theorem Y; the limits defining the amplitudes are analytic by the uniformly convergent integrals on a small complex ball with the same exponential estimates. Here $`b/a`$ is not integral. For the two solutions the third and fifth powers of the fast mode both vanish, the latter by the displayed choice of $`X^2`$ and the degree-five calculation of Theorem Y. The seventh is nonzero by its coprimality test. Thus the first difference is exactly at $`7b=p_{\rm triangle}`$.

Finally, near zero all records in the proof have expansions to any finite order in powers with polynomial logarithms, by (Y6) or the scalar graph. If $`J_0`$ differs then the leading coefficients of $`I`$ differ. For a first difference $`c r^\alpha(\log r)^j(1+o(1))`$ in $`J`$ with $`\alpha>0`$, integration of $`(r v^2)_r=2J`$ preserves this order with multiplier $`2/(1+\alpha)`$. The positive common limit of $`v`$ gives a nonzero corresponding difference in $`1/v`$. Integration of $`d\tau/dr=\sqrt r/v`$ raises the exponent by $`3/2`$. Inversion using the mean value theorem and $`\tau\sim 2 r^{3/2}/(3\sqrt{2J_0})`$ then gives a first difference in $`I=r^2`$ of order $`\tau^{(4+2\alpha)/3}(\log\tau)^j`$ with nonzero leading coefficient. This proves the stated local comparison and sharpness. $`\square`$
