# The degree-20 test for a known-mass binary

[Subject index](README.md#reading-the-motion-from-its-size) · [Reader’s guide](../SizeRecords.md) · [Lean coverage](../ProofIndex.md) · [Example check](../../checks/research/verify_binary_cutoff.py)

**Research draft.** Lean now proves the [sharp order of 20 for known masses and gravity](../Twenty.md). The draft below gives the original computer-assisted argument.

<details>
<summary>Definitions and results used below</summary>

* [Y · Size histories that end in total collision](collapse_inertia.md)
* [BI · What a two-body collision reveals](binary_identification.md)

</details>

**Theorem BU (computer-assisted).** Supply the three positive masses and $`G>0`$. On the incoming or outgoing side of **any** isolated binary, the inertia coefficients through degree **20** in the signed cube root of elapsed time determine the full relative collision state. This includes the sign and value of the limiting inner energy. Two inequivalent physical histories with the same masses agree through degree **19**. Use the same orthogonal and equal-mass symmetries as in [Theorem BI](binary_identification.md). Neither conserved quantity is supplied.

Consequently the local criterion on two histories aligned at such a singularity is

```math
                     I_1(t)-I_2(t)=o(|t-t_b|^{20/3}).
```

It identifies the whole incoming motion and the analytic binary continuation. Equality of analytic size records at an ordinary point is sufficient whenever one motion has a binary in either time direction. Combining this with Theorem Y covers every finite singular endpoint. The measurement is the exact centered mass-weighted inertia in known units. The high order at a singularity is one reason why extracting the data from a noisy record could be difficult.

We give the reduction, the precise arithmetic tests and a lower-bound construction. The two short programs [polynomial elimination](../../checks/research/verify_binary_uniqueness.py) and [real exclusion and matching example](../../checks/research/verify_binary_cutoff.py) regenerate the input polynomials directly from Newton's equations. The modular test has both a degree argument and a characteristic-zero divisibility check. The region adjacent to an infinite parameter is treated by a change of variables.

## Reducing two possible signs to one polynomial system

Use the normalization and coefficients $`j_k`$ of (BI1)–(BI3). By Theorem BI the only ambiguity to test is a positive inner parameter $`\zeta`$ in one seed and $`-\zeta`$ in the other. Subscripts $`0,1`$ denote these two choices. The common masses give common $`r,c,H`$. The common coefficients through ten require

```math
 p_1=p_0,\quad V_0-V_1=4\zeta/5,\qquad
             75Hr(x_1^2-x_0^2)=2\zeta^3 .
```

We may order the pair to make $`x_1>0`$, allowing $`c`$ of either sign. Define

```math
\begin{split}
 a&=x_1-x_0>0,\qquad b=x_1+x_0>0,\qquad
 A=a^2,\quad B=b^2,\quad S=A+B<4,\\ L&=c/(a\zeta),\qquad Z=1/r>1,\qquad t=r/\zeta^2>0,\qquad J=t+A L^2,\\ R_0&=Hr/\zeta^3=2/(75ab),\qquad \zeta^{-2}=tZ.
\end{split}
```

Here $`t`$ is a dimensionless parameter in the proof. The mass relation gives

```math
    Z-1=\tfrac{75}{2}\sqrt{AB}\,(4J-3AL^2)^{3/2}.
    \tag{BU1}
```

For polynomial tests write $`M=(Z-1)^2-(75/2)^2 AB(4J-3AL^2)^3`$.

Equality of $`j_{13}`$ gives $`x_1y_1-x_0y_0=(5/2)p_0(x_1^2-x_0^2)`$. Therefore one can write with real $`P,Q,W`$

```math
 \begin{split}
 p_i&=\zeta^{3/2}\sqrt{ab}\,P,\qquad
 y_i=\zeta^{3/2}\sqrt{ab}\big((5/2)P x_i+Q x_{1-i}\big),\\ V_i&=\zeta^3\big(ab W+(-1)^i(2/5)tZ\big).
 \end{split}                                                        \tag{BU2}
```

This works at $`x_0=0`$ since $`x_1>0`$. In particular $`W>0`$ even if one $`V_i`$ is zero.

For clarity we describe how to reproduce every polynomial used below. Take $`j_k(1)-j_k(0)`$ from (BI1), divide by $`\zeta^{(k-4)/2} R_0`$, and remove the common factor $`\sqrt{ab}`$ when $`k`$ is odd. Substitute the definitions. For a monomial with exponents $`(i,j,h,d,m,n,w,f)`$ on $`(r,c,H,x,p,y,V,z)`$ the power of $`\zeta`$ after division is

```math
       [2j+6h+3(m+n)+6w+2f-(k-4)]/2 .
```

It is even in every nonzero term used here. Replace $`\zeta^{-2}`$ by $`t Z`$. Clear monomial denominators, cancel the minimum powers of $`a,b`$, replace their remaining even powers by powers of $`A,B`$, and remove integer content. Denote the resulting row by $`d_k`$. In particular $`d_{10},d_{11},d_{13}`$ vanish. The equations $`d_{12}=d_{14}=0`$ are

```math
\begin{split}
  88 Z &=96-72S+A L(300-125 A-375 B),\\ (13125S-22500)J&=1008+(6000-5000A-2500S)L .
\end{split}                                                         \tag{BU3}
```

The $`W`$ coefficient of $`d_{16}`$ is $`-708246000 AB`$. Solve for $`W`$. Substitute this and the first equation in all remaining rows, replace $`t`$ by $`J-AL^2`$ and $`B`$ by $`S-A`$, clearing denominators which are constant multiples of monomials in $`A,B`$. Write $`f_k`$ for those rows and $`f_0`$ for $`M`$ treated the same way. Scalar multiples are immaterial. Whenever $`J`$ is eliminated, use the second equation of (BU3).

There are two possible divisors to check first. If $`L=0`$ then $`S<1/9`$ from $`Z>1`$, inconsistent with $`J>0`$ in (BU3). If $`S=12/7`$, then

```math
 L=\frac{1008}{5000A-12000/7},\qquad
  88(Z-1)=-808/7+AL(250A-2400/7).
```

For $`L>0`$ a positive product needs $`A>48/35`$. Then $`AL<0.27`$ and the product is less than 24. For $`L<0`$ one has $`A<12/35`$, $`B>1`$, $`D=A|L|>808/2400`$ and $`|L|>0.98`$. By (BU1),
$`Z-1>(75/2)D^2\sqrt B\,|L|>12D`$, whereas the last display gives $`Z-1<4D`$. Thus $`S=12/7`$ is impossible.

## Nonzero velocity projections

First suppose $`(P,Q)\ne(0,0)`$. Eliminate $`J`$ and clear its denominator. The rows at 15 and 17 are linear homogeneous in $`(P,Q)`$. Their determinant $`D`$ must vanish. Write the remaining rows needed here as

```math
 f_{18}=h_0+q_0,\qquad f_{20}=h_1+q_1,\qquad f_{19}=c_1+c_3 ,
```

where the $`h_i`$ are independent of $`(P,Q)`$, the $`q_i`$ are quadratic forms, and $`c_i`$ is homogeneous of degree $`i`$. This notation in the rest of this section uses the rows after eliminating $`J`$. For each linear row $`\alpha P+\beta Q`$ evaluate the homogeneous forms at $`(\beta,-\alpha)`$ and use

```math
       q_0h_1-q_1h_0,\qquad q_0c_1-c_3h_0,\qquad q_1c_1-c_3h_1 .
       \tag{BU4}
```

All three must vanish, by eliminating the squared multiplier of this vector. If the linear row is zero, all three tests vanish automatically and remain necessary. This avoids a rank assumption.

The following is a precise certificate of inconsistency. Take the eight polynomials $`D,f_0`$, the three expressions (BU4) from row 15, then the three from row 17. In this elimination one may remove only nonzero numerical factors and powers of $`A,S-A,L,S,7S-12`$, all proved nonzero. At every reduction take the primitive integer polynomial after these removals. Compute the seven resultants in $`L`$ of the first polynomial against each other polynomial. In order, call the reduced results $`g_0,\ldots,g_6`$ in $`A,S`$. All resultants here are ordinary Sylvester resultants. A common affine root gives a necessary zero even if a leading coefficient vanishes in a specialization.

Form $`h_i(S)=\mathop{\mathrm{Res}}\nolimits_A(g_0,g_i)`$ for $`1\le i\le6`$. The exact tests in the program are as follows.

* Modulo the prime $`1\,000\,000\,007`$, their degrees are respectively $`873,864,834,873,864,834`$. The degrees in $`A`$ of the inputs are preserved. The gcd of all six reduced univariates is $`(7S-12)^6`$ up to a nonzero constant.
* Over the integers $`g_0,g_2`$ have respective total degrees $`27,34`$, respective $`A`$ degrees $`24,34`$, and after replacing $`(A,S)`$ by $`(A+S,2S)`$ their $`S`$ degrees are $`21,25`$.
* At $`S=12/7`$ let $`\phi=9065 A^2-19509 A+5904`$, which has two distinct roots. The specialization of $`g_0`$ keeps degree 24 and contains $`\phi`$ exactly to the third power. Its first two derivatives in $`S`$ contain $`\phi^2`$ and $`\phi`$ respectively. Each other $`g_i`$ contains $`\phi`$ after specialization.

Here is why these finite computations suffice. We first bound the degree of $`h_2`$ without reduction. After the indicated shift, set $`A=X/\epsilon`$, $`S=1/\epsilon`$ and multiply the two polynomials by $`\epsilon^{27},\epsilon^{34}`$. At power $`X^i`$ the coefficients have orders at least $`\max(0,6-i)`$ and $`\max(0,9-i)`$ respectively. In the Sylvester matrix number columns from zero in ascending power. The heights of the shifted rows are $`6,\ldots,39`$ and $`9,\ldots,32`$. An entry in column $`k`$ of height $`b`$ has order at least $`\max(0,b-k)`$. This is at least $`(15-k)_+-(15-b)_+`$, so the determinant has order at least

```math
               (1+\cdots+15)-(1+\cdots+9)-(1+\cdots+6)=54.
```

The determinant equals $`\epsilon^{34\cdot27+24\cdot34-24\cdot34}h_2(2/\epsilon)`$ up to sign, by the scaling and translation formulas. Thus $`\deg h_2\le864`$ and its leading degree survives reduction.

Next, every $`h_i`$ over characteristic zero contains $`(7S-12)^6`$. Indeed near each root $`\alpha`$ of $`\phi`$ there are three roots of $`g_0`$ with $`|A-\alpha|=O(|S-12/7|)`$. For example, with $`\eta=S-12/7`$, scale $`A=\alpha+\eta v`$. After division by $`\eta^3`$ the polynomial converges on bounded $`v`$ to a cubic with nonzero top coefficient by the derivative tests. A large circle enclosing its three roots works for all small $`\eta`$. At each of the six roots $`g_i=O(\eta)`$. The other roots stay bounded. The product formula for resultants proves the divisibility.

After removing this common factor the modular gcd is constant. Any additional primitive integer factor common in characteristic zero would retain its degree by divisibility into $`h_2`$ and the surviving degree there. This proves there can be no such factor. Thus only $`S=12/7`$ could occur, which has already been excluded.

## Both velocity projections zero

Now set $`P=Q=0`$. We give the real certificate through degree 20. Write $`F=ABW`$ after substituting (BU3) for $`Z`$ and $`d_{16}=0`$ for $`W`$, with $`B=S-A`$. This is a polynomial. We must have $`F>0`$ and $`f_0=f_{18}=f_{20}=0`$.

**Large parameter.** If $`D=A|L|\ge128`$, then

```math
    (75/2)D^3\sqrt B/A < Z-1\le(8+1200D)/88<14 D.
```

Thus $`\sqrt B<56/(37.5D^2)<0.0001`$. Since $`J>D^2/A`$, the second equation of (BU3) gives

```math
 |13125S-22500|<24000/D+4032/D^2<188 .
```

It follows that $`1.69<A<1.73`$. Now $`300-125A-375B>0`$, so $`L>0`$ by $`Z>1`$. The right hand side of the second equation of (BU3) is negative, forcing $`A<S<12/7<1.72`$. Set $`w=1/L`$, $`g=L^2/J`$. On the box

```math
  1.69\le A\le1.72,\quad 0\le B\le 10^{-4},\quad
  0\le w\le1/50,\quad 0\le g\le3/5
```

the polynomial $`-w^3g F`$ after this substitution has **120 strictly positive** tensor Bernstein coefficients. The box contains the proposed point as $`g<1/A`$ and $`w=A/D`$. This contradicts $`F>0`$.

**Remaining compact calculation.** Fix the signs $`\sigma`$ of $`L`$ and $`\delta`$ of $`d=13125S-22500`$. Substitute

```math
 \begin{gathered}
 X=A(1+|L|),\qquad U=\frac{|L|}{1+|L|},\qquad h=1-U,\\ A=Xh,\quad L=\sigma U/h,\quad S=Xh+B,\qquad
 N=1008h+(6000-5000Xh-2500S)\sigma U,\qquad J=N/(dh).
 \end{gathered}
```

The new domain is contained in $`[0,132]\times[0,4]\times[0,1]`$ in $`(X,B,U)`$. With $`Z`$ given by (BU3), the following six polynomials are strictly positive at any solution:

```math
        4-S,\quad Z-1,\quad \delta d,\quad
        \delta(N-XU^2d),\quad
        (Z-1)^2h^2-(75/2)^2 B X^4U^6,\quad \delta d h F .
```

The fourth uses $`J>AL^2`$ and the fifth uses this inequality in (BU1). The last three tests must be zero:

```math
                d^3 h^2 f_0,\qquad d^2 h f_{18},\qquad
                d^2 h^2 f_{20}.
```

The indicated multipliers clear all denominators. In forming the $`f_i`$ here, substitute $`W,Z,t,B`$ as specified after (BU3) and take the numerator over the common monomial denominator **before** inserting $`J=N/(dh)`$. The program explicitly tests the nonnegative exponents in each term.

For each of the four sign choices start with the entire closed box. A nonpositive maximum Bernstein coefficient of a strict test excludes a box. An equality test excludes it when all its coefficients have one strict sign. Subdivide any unresolved box through an axis midpoint. The [integer check](../../checks/research/verify_binary_cutoff.py) covers both halves at every division. The following counts include the root boxes.

| $`\sigma`$ | $`\delta`$ | Boxes | Excluded leaves | Deepest splits along $`X,B,U`$ |
|:---:|:---:|---:|---:|:---:|
| $`+`$ | $`+`$ | 13,157 | 6,579 | $`9,11,16`$ |
| $`+`$ | $`-`$ | 16,145 | 8,073 | $`10,11,16`$ |
| $`-`$ | $`+`$ | 21,379 | 10,690 | $`10,5,11`$ |
| $`-`$ | $`-`$ | 15,007 | 7,504 | $`14,8,11`$ |

For reproducibility, on a unit axis the monomial $`x^k`$ in degree $`n`$ has Bernstein coefficients $`\binom{i}{k}/\binom{n}{k}`$ at index $`i`$. This follows from the binomial theorem. First map each interval affinely to a unit parameter and apply this rule one axis at a time. Tensor basis functions are nonnegative and sum to one. The verifier scales each entire coefficient array by a common positive integer to clear denominators. For degree $`n`$ at a split, use adjacent sums instead of averages in de Casteljau's algorithm and multiply the extreme entries of sum row $`k`$ by $`2^{n-k}`$. Thus each half has uniform positive multiplier $`2^n`$. Floating point is used only to choose the axis of subdivision. The 65,688-box calculation excludes the remaining case.

## Two actual motions meeting all the shorter tests

Take $`A=B`$, hence $`x_0=0`$, $`x_1=\sqrt A`$, and $`P=Q=0`$. Use $`S=2A`$, solve (BU3), and take $`W=F/A^2`$. This leaves only $`f_0=f_{18}=0`$ through degree 19. Odd rows vanish by (BU2) and time symmetry. The verifier proves a root in the square of radius $`10^{-26}`$ about

```math
    (A,L)=(0.029664355871535049216265128680045748,
          -0.244626928549425870187711925802256027).
```

Specifically, substitute this center plus $`10^{-26}\xi`$ into the two polynomial numerators after inserting $`J`$. Call the resulting pair $`g`$. The map $`\xi\mapsto\xi-g'(0)^{-1}g(\xi)`$ has, on each component, sum of absolute polynomial coefficients below $`10^{-6}`$ and sum weighted by total degree below $`10^{-6}`$. It maps the closed unit square into itself and is a strict contraction in the maximum norm. The numerator from row 20 has constant coefficient strictly larger in absolute value than the sum of the other absolute coefficients. Its sign is fixed.

The same constant-dominance test on the relevant numerators and denominators gives

```math
       0 < A<1,\quad L<0,\quad 26250A-22500<0,\quad
       Z>1,\quad t=J-AL^2>0,\quad AW>2tZ/5 .
```

Recover $`r=1/Z`$, $`\zeta=(tZ)^{-1/2}`$ and $`c=\sqrt A L\zeta`$. Reverse the inner labeling for the convention $`c\ge0`$ if desired. Equation (BU1) has the correct sign. The physical masses are positive by $`u^2=c^2+4r`$ and the formulas of Theorem BI. Both $`V_i`$ are positive. In each case take the outer velocity perpendicular to both unit vectors. These are real spatial seeds with the same masses, and the KS solution gives both analytic histories. Normalize the two physical scales identically. They are inequivalent since $`x_0^2\ne x_1^2`$. This proves sharpness and completes the proof. $`\square`$

## A second algebraic check for the last case

One can also exclude the case $`P=Q=0`$ using degree 22 without the box estimates. Here are the details of the additional run in the polynomial verifier. After removing the allowed factors, take in order the resultants in $`L`$ of the pairs of rows

```math
               (18,20),\quad(18,0),\quad(18,22),\quad(20,22)
```

after eliminating $`J`$. Let $`g_i`$ be the four reduced polynomials. As before take resultants of $`g_0`$ with the other three in $`A`$. Modulo the same prime their degrees are $`1408,1408,1440`$, with gcd $`(7S-12)(5S-12)^5`$ up to scale. The first degree attains its upper bound, since $`g_0`$ has total and $`A`$ degree 32 and $`g_1`$ has total degree 44.

Over the rationals all four $`g_i`$ specialize to zero at $`(A,S)=(12/7,12/7)`$. At $`S=12/5`$ the first two have gcd $`A`$ up to scale, and $`g_0`$ has a simple root at zero. Write $`\eta=S-12/5`$. Its constant term in $`A`$ is $`O(\eta^3)`$, so this root extends with $`A=O(\eta^3)`$. Each other polynomial has constant term $`O(\eta^5)`$ and linear coefficient $`O(\eta^2)`$. Substituting the extending root therefore gives $`O(\eta^5)`$. Dividing $`g_0`$ by the monic linear factor of that root over local analytic functions shows divisibility of each resultant by $`(5S-12)^5`$. This proves the characteristic-zero gcd by the same degree argument. Neither $`S=12/7`$ nor $`A=0`$ is admissible. This additional check uses the same Newton recurrence and addresses uniqueness alone.
