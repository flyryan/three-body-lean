# What a two-body collision reveals

[Subject index](README.md#reading-the-motion-from-its-size) · [Reader’s guide](../SizeRecords.md) · [Lean coverage](../ProofIndex.md) · [Example check](../../checks/research/verify_binary_identification.py)

**Research draft.** Lean now proves that [order 16 leaves at most 120 orbits](../FiniteOrbits.md) without knowing the masses. The generic claim at order 14 in part 1 remains a draft.

An isolated binary leaves a cusp in the measured moment of inertia. Let $`s`$ be proportional to the signed cube root of elapsed physical time from the collision. Use the value and the coefficients **through** the indicated degree in $`s`$ on either side. Here $`G>0`$ is known, and all masses are positive. Recovery allows simultaneous relabeling, a common orthogonal map, translation and boost.

**Theorem BI.**

1. With **no masses supplied**, degree 14 determines the masses and the whole collision state generically. No energy or angular momentum is needed. Degree 13 has physical ambiguities on an open set.
2. At **every** binary, with no masses or conserved quantities supplied, degree 16 leaves a finite set of physical candidates. This is sharp for finiteness. At some binaries even with masses, energy and angular momentum magnitude all fixed, an interval of inequivalent states agrees through degree 15.
3. With known masses, degree 16 leaves at most two candidates, one per sign of the limiting inner energy. With either energy or angular momentum magnitude also given, it leaves just one on every physical input.

The assertions about degree 16 concern the list matching the indicated truncation. Later coefficients may narrow it further. The theorem makes no genericity assumption on the direction or on the relative speed of the third body except in part 1. As in the [binary collision analysis](collision_trace_inverse.md), agreement of ordinary analytic size records propagates to the same binary time. Thus part 2 also bounds the ambiguity among all ordinary realizations of a record leading to an isolated binary. With known masses and a supplied invariant there need be no actual observation at the singularity.

## Dimensionless collision data

Write $`I_0>0`$ for the limiting inertia and $`C_4>0`$ for the physical coefficient of $`|t-t_b|^{4/3}`$. Let

```math
        \tau=(I_0/C_4)^{3/4},\qquad
        t=t_b+\tau s^3,\qquad I/I_0=\sum j_k s^k .
```

Use the two mass-normalized Jacobi vectors $`X,Y`$ for the pair displacement $`q_2-q_1`$ and the displacement of body 3 from its mass center, both divided by $`\sqrt{I_0}`$. Order the pair so $`m_1\ge m_2`$, and use

```math
 \begin{gathered}
 m=m_1+m_2,\quad \alpha=m_1/m,\quad\beta=1-\alpha,\quad
 \mu=m\alpha\beta,\quad \nu=mm_3/(m+m_3),\\ r=m_3/(m+m_3),\qquad u=\sqrt{\nu/\mu},\qquad c=(\alpha-\beta)u,\qquad
 H=u^3/(1-r),\qquad R=Hr .
 \end{gathered}
```

In particular $`c^2=u^2-4r`$, $`H-R=u^3`$. Conversely $`r,u`$ give $`\alpha=(1+c/u)/2`$, and

```math
             m^5=\frac{4C_4^3}{81G^2(\alpha\beta)^3}
```

by the cusp formula. We can allow any labeling while reconstructing the unknown triple, putting the two colliding masses first. When the masses are known the same cusp formula selects the pair.

Write $`X=s^2 U`$, $`U(0)=n`$, $`Y(0)=e`$, $`[s^3]Y=v`$. The two unit vectors $`n,e`$ and vector $`v`$ are specified up to orthogonal maps by

```math
 x=n\cdot e,\qquad p=e\cdot v,\qquad y=n\cdot v,\qquad V=v\cdot v.
```

With $`\epsilon=E\tau^2/I_0`$ put $`z=(9/2)(V/2-2H/9-\epsilon)`$, a signed multiple of the negative inner energy. At $`c=0`$ we identify $`(x,y)`$ with $`(-x,-y)`$. The physical test on $`(x,p,y,V)`$ is simply that the Gram matrix is positive semidefinite. Every such seed gives a regularized collision by the KS construction.

## Coefficient rule

Use an auxiliary variable $`w`$ taking values $`-\beta u,\alpha u`$ with probabilities $`\alpha,\beta`$. Thus $`w^2=cw+r`$ and $`\langle w\rangle=0`$, where brackets mean the weighted average. Put $`B=Y-ws^2U`$, $`D=s\partial_s`$. In these units the positive potential is $`2/9`$ times $`1/|X|+H\langle1/|B|\rangle`$. Newton's equations read

```math
\begin{split}
   (D+2)(D-1)U&=-2U/|U|^3+2Hs^4\langle w B/|B|^3\rangle,\\ D(D-3)Y&=-2Hs^6\langle B/|B|^3\rangle .
\end{split}                                                        \tag{BI1}
```

Use $`U_1=0`$, $`U_2=-zn/5`$ from radial energy. At each degree $`k>2`$ set the unknown $`U_k`$ to zero in the right side. Invert $`k(k+1)\mathrm{Id}-6nn^t`$ on the result. For $`Y`$ use its initial terms and invert $`k(k-3)`$ starting at degree four. Compute
$`j_k=[s^k](|Y|^2+s^4|U|^2)`$. This proves a rational polynomial recipe for all coefficients, retaining the physical Gram variables. Represent a function of $`w`$ by its two coefficients on $`1,w`$ and reduce products by the displayed quadratic. A scalar or algebra-valued power $`b=a^{-3/2}`$ with $`a_0=1`$ uses

```math
            b_k=\sum_{i=1}^k(-i-2k)a_i b_{k-i}/(2k).
```

This also specifies the exact arithmetic for the degree-sixteen identities below. See the [series and inverse](../../checks/src/binary_observation.py) and [algebraic checks](../../checks/research/verify_binary_identification.py).

Set

```math
   C=R(3x^2-1),\quad D_3=Rc x(5x^2-3),\quad
   K=R(c^2+r)(35x^4-30x^2+3).
```

The independent rows through degree fourteen are

```math
\begin{aligned}
 j_3&=2p,\qquad j_6=V-2H/9-2z/5,\qquad j_8=z^2/175,\qquad j_9=-2Hp/27,\\ 7875j_{10}&=8(25C+z^3),\\ 32744250 j_{12}&=-606375H(V-2H/9)+1819125Hp^2
                  +551250D_3-264600Cz+6966z^4,\\ 91j_{13}&=-4R(5px^2-p-2xy),\\ 197071875 j_{14}&=590625K-1575000D_3z-22000Cz^2+9704z^5 .
\end{aligned}                                                       \tag{BI2}
```

The others are $`j_0=j_4=1`$ and zeros. Once a sign of $`z`$ has been chosen, $`C`$ is known and $`D_3,K,V`$ are **affine functions of $`H`$**.

If $`H,r`$ are known, so is $`x^2`$. For $`x\ne0`$ the thirteenth row fixes $`xy`$. Unless $`c=0`$ or $`x^2=3/5`$, $`D_3`$ fixes the sign of $`x`$. At $`c=0`$ either sign gives the same physical orbit after exchange. At $`x^2=3/5`$, replacing $`(x,y)`$ by $`(-x,-y)`$ changes $`j_{16}`$ by

```math
                     63Hcrx(c^2+2r)/3250,
```

nonzero if $`c>0`$. At $`x=0`$ the dependence on $`y`$ in $`j_{15}`$ is $`-2Hcr y/63`$. If $`c=0`$ too, $`j_{16}`$ contains $`73Hr y^2/2600`$ with no linear term. These evaluations follow by (BI1). This proves the at-most-two assertion. Given energy, substitute $`z`$ in $`j_6`$ to fix $`V`$ and $`z`$ uniquely. Given the angular momentum magnitude, the normalized outer momentum gives $`V-p^2`$ directly because the inner angular momentum vanishes. The same conclusion follows.

At $`x=c=0`$ choose $`V>p^2`$ and vary $`y`$ over $`0<y<\sqrt{V-p^2}`$. All the coefficients through degree fifteen are unchanged with energy and spin magnitude fixed. This proves sharpness for the finite-list result. Even at unequal pair masses one can take $`x^2=3/5`$ and $`p=y=0`$ and exchange the two signs of $`x`$. These inequivalent seeds agree through degree fifteen.

## Recovering the masses generically

For each sign of $`z`$, two necessary equations follow by eliminating $`x^2,c^2`$ in (BI2):

```math
\begin{split}
 (Hu^2-4R)(R+C)(5C-4R)^2-27HRD_3^2&=0,\\ (Hu^2-3R)(35C^2-20RC-28R^2)-9HRK&=0.
\end{split}                                                        \tag{BI3}
```

When $`p\ne0`$, $`H=-27j_9/j_3`$ is known. Substitute $`R=H-u^3`$. These are polynomials of degrees 12 and 9 in $`u`$. For a generic physical seed their greatest common divisor has degree one at the true sign, and degree zero at the other. A certificate is obtained by taking

```math
 (r,c,H,x,p,y,V,z)=(1/4,3/4,125/48,1/3,1/7,-1/3,2,1).
 \tag{BI4}
```

Substitution and the Euclidean algorithm give monic divisors $`u-5/4`$ and $`1`$, respectively. The degrees of the two polynomials persist, and the conditions for larger common divisors are determinantal equations in their coefficients. They therefore fail off a proper algebraic set in the seed parameters. For example use $`u`$ and $`c/u`$ as two independent coordinates, $`r=u^2(1-(c/u)^2)/4`$, with $`x,p,y,V,z`$ free in the open physical region. This shows density, including with either sign of $`z`$. At the generic point $`x\ne0`$, $`x^2\ne3/5`$, so (BI2) suffices.

Degree thirteen has an open ambiguity. Fix $`H=125/48`$ and $`C=0`$. Take $`x=1/\sqrt3`$, $`p=1/7`$, $`V=2`$, $`y=px`$, $`z=1`$. Thus $`j_{13}=0`$ and the remaining unknown directional datum $`D_3`$ is a fixed nonzero multiple of $`r c`$. Set

```math
            r=1-u^3/H,\qquad b(u)=r^2(u^2-4r).
```

Both $`u=5/4`$ and a second root between $`1.265`$ and $`1.266`$ have the same $`b`$ and are physical. The derivative is nonzero at both, as certified by the squarefree polynomial and rational sign brackets in the verifier. The two values of $`c`$ are positive, hence the two values of $`D_3`$ agree. The two solutions persist under small variations of **all** seed parameters. Indeed use $`j_3,j_9,j_8,j_6`$ to specify $`p,H,z,V`$ on the chosen sign, and solve for $`x`$ from $`C`$, then $`u`$ from $`D_3`$ using the nonzero derivative along the fixed-$`C`$ curve, then $`y`$ from $`j_{13}`$. The Gram constraints are strict. An arbitrary physical cusp fixes the total mass scale for each branch. The ratios, and hence the mass-labeled collision data, differ. This proves the generic sharpness claim.

## Why no continuum of masses survives at a turning point

We prove finiteness even if $`p=0`$ and $`j_9`$ gives no information. Fix a sign of $`z`$ and impose all the polynomial rows through degree sixteen, including the identities among $`r,c,u,R,H`$ and $`HR\ne0`$. We can work over the complex numbers. At a fixed $`H\ne0`$ the degree-twelve equation (BI3) gives finitely many $`u`$. The remaining parameters have finitely many values by the directional calculations, which also work over the complex numbers (at $`c^2+2r=0`$ one may simply retain both signs of $`x`$).

If there were infinitely many values of $`H`$, there would be a sequence with $`|H|\to\infty`$. This follows from constructibility of the projection to the complex line, or just from elimination over an algebraically closed field. On this sequence, by (BI2),

```math
   V=2H/9+O(1),\quad C=\text{constant},\quad
   D_3,K=O(|H|),\quad x^2=(R+C)/(3R).
```

Both $`D_3`$ and $`K`$ are affine in $`H`$, so each is either constant or grows in modulus comparably to $`|H|`$. We pass to subsequences on the extended complex plane.

**Suppose $`|R|\to\infty`$.** Then $`x^2\to1/3`$ and the formulas for $`D_3,K`$ imply

```math
              c=O(|H/R|),\qquad c^2+r=O(|H/R|).
```

Thus $`r=R/H`$ cannot be unbounded. If $`r\to0`$ then $`u^3=H-R`$ gives $`|c|`$ comparable to $`|H|^{1/3}`$. The second estimate forces $`|R|=O(|H|^{1/3})`$, and $`|D_3|`$ grows without bound but is $`O(|H|^{2/3})`$, a contradiction. If $`r`$ has nonzero finite limit, $`c,u`$ stay bounded, so $`r\to1`$. The thirteenth row bounds $`y`$ since $`x^2\to1/3`$. In this case the leading value from (BI1) is

```math
              \lim j_{16}/H^2=-547/1719900 .
```

For a short calculation, the terms that can contribute are

```math
 \frac{1}{198648450000}
 \left[\begin{aligned}
 &H^2 r^2(420131250 x^4+244860000 x^2+221663750)\\ &+H^2 r(2350309500 x^2-783436500)\\ &+ H V r(2788718625-13943593125 x^2)
 \end{aligned}\right].
```

This nonzero limit contradicts the observed constant coefficient.

**Suppose $`R`$ stays bounded.** Now $`|c|`$ is comparable to $`|H|^{1/3}`$. If $`R`$ has a nonzero limit then $`x`$ is bounded. Both $`D_3,K`$ grow sublinearly and hence are bounded. Their defining formulas require a common limiting zero of $`x(5x^2-3)`$ and $`35x^4-30x^2+3`$, impossible. If $`R\to0`$ with $`C\ne0`$ then $`|x|`$ is comparable to $`|R|^{-1/2}`$. Thus $`|D_3|`$ is comparable to $`|H|^{1/3}/\sqrt{|R|}`$ and must grow linearly. This forces $`|R|`$ comparable to $`|H|^{-4/3}`$, making $`|K|`$ grow quadratically. Finally if $`R\to0`$ with $`C=0`$ then $`x^2=1/3`$ exactly. Both $`D_3,K`$ are sublinear and hence constant, $`D_3\ne0`$, yet $`|K/D_3|\to\infty`$. This exhausts all alternatives and proves finiteness. $`\square`$

For an explicit loose bound, use $`R,u,c,x,y`$ as variables after substituting $`H=R+u^3`$, $`r=R/H`$ and $`V=2H/9+\text{constant}`$. Clear denominators with $`H\ne0`$. The degree of each polynomial needed through degree sixteen is at most 12 (including $`Hc^2-Hu^2+4R`$). All admissible complex solutions are isolated. Five generic linear combinations of the polynomials preserve their isolation, by cutting positive-dimensional components successively in the open set $`HR\ne0`$. Bézout gives at most $`2\cdot12^5`$ candidates across both signs, before real positivity or symmetry tests.

## Arithmetic scope

The exact algorithm for real algebraic data could always use real polynomial elimination with signs. The implementation uses univariate gcds and resultants instead. With unknown masses its input is rational normalized data with rational $`|z|`$. It checks by exact root counts that every necessary positive projection root is rational. If this fails it reports an unsupported calculation. With supplied ratios it can handle the algebraic directions in the examples. It tests every returned physical Gram matrix and re-expands its entire input record. A successful list is exhaustive for the supplied truncation. The [replay](../../checks/research/verify_binary_identification.py) checks both directional identities, the limiting coefficient in the finiteness argument, (BI4) with masses $`(12,3,5)`$, six stationary outer examples, ambiguity families, and an independent spatial KS series through degree eighteen.
