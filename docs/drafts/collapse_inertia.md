# Size histories that end in total collision

[Subject index](README.md#reading-the-motion-from-its-size) · [Reader’s guide](../SizeRecords.md) · [Lean coverage](../ProofIndex.md) · [Example check](../../checks/research/verify_collapse_inertia.py)

**Research draft.** The full argument has not been verified in Lean.

<details>
<summary>Definitions and results used below</summary>

* [S5–S8 · Starting at a triple collision](ejection_chart.md)

</details>

Let $`I(t)=\sum m_i|q_i-q_{\rm cm}|^2`$ in physical time. A record means the exact analytic germ at any one ordinary time. Continue isolated binaries by their analytic regularization. Stop at the first total collision in each time direction.

**Theorem Y (no genericity restriction).** Fix any three positive masses and $`G>0`$. If one motion has a total collision in either time direction, **every** motion with its record has the same relative initial state up to a fixed orthogonal map and an exchange of equal masses. Center position and center velocity are unobserved. No energy, spin, collision time, approach direction, or starting positions are supplied. Any finite number of intervening alignments and isolated binaries is allowed. This includes the wholly collinear problem.

This is exact identification from an observation. Deciding if a proposed state ever reaches the singularity is a different problem. There is also a finite, very large, ordinary jet version. Apply the [finite order theorem](finite_observation_order.md) to the pair. Since one copy has phase rank at most two, its mixed comparison bound $`695\,387\,474\,666\,581\,761\,478\,656`$ suffices even against a spatial competitor. One could impose these finite equations on the relative Gram entries and positive reciprocals, without imposing a collapse constraint. Nothing here suggests a numerically usable order for that procedure.

## What can be read at the singular end

Analytic equality persists to the first intervening singularity. At an isolated binary, $`I`$ has a positive limit and $`I''=4E+2U`$ diverges, where $`E=K-U`$ and $`U`$ is the positive Newtonian potential. At a total collision $`I`$ tends to zero. The two motions must therefore hit the same kind of singularity at the same time. At a binary the two analytic expansions in the signed cube root of time from the event coincide on one side, hence on both. The [binary chart](collision_trace_inverse.md) and the [terminal limit argument](collapse_action.md) justify this continuation and the finite number of events before a total collision. These conclusions about the times also hold for different masses.

Read time from total collision outwards. Put $`r=\sqrt I`$ and $`W=\sum_{i<j}m_i m_j`$, $`M_{\rm tot}=\sum m_i`$, $`\kappa=G\sqrt{W^3/M_{\rm tot}}`$. On a short expanding segment we can read

```math
   J(r)=r I''(t)/2=\mathcal U+2Er,\qquad \mathcal U=rU.
   \tag{Y1}
```

Here $`I''`$ is still a physical derivative. By the terminal limit argument, angular momentum is zero. The limiting shape is either equilateral, with $`\mathcal U\to\kappa`$, or Euler, with a strictly larger limit. In the latter case the whole motion stays on one fixed line. In the former it stays in one plane and is noncollinear for a short initial interval. We first deal with the line.

## The three possible middle bodies

In the angular mass circle of the [collinear reconstruction](collinear_inertia_rigidity.md) the limiting potential $`V_*`$ is the minimum of $`V(\theta)=\mathcal U`$ on the ordering arc. If $`\lambda`$ is the unused eigenvalue of the mass-normalized force matrix there, then

```math
        V''(\theta_*)=V_*+2\lambda,\qquad \lambda>V_*.
```

Indeed the ambient second derivative along the unit tangent to the circle is $`2\lambda`$, by differentiating the reciprocal of each signed linear gap twice. The circle contributes $`V_*`$. The strict inequality follows by varying the Gram matrix toward the equilateral minimum, as in the terminal limit argument. The shape exponent in $`s=\log r`$ is the positive root
$`\rho(\rho+1/2)=V''/(2V_*)`$, thus $`\rho>1`$. To see the decay bound directly, write $`p=d\theta/ds`$ and $`v=\sqrt r\,dr/dt`$. The angular equation gives

```math
 \theta_s=p,\quad p_s= V_\theta/v^2-(1/2+v_s/v)p,\qquad
 v^2=2(V+Er)/(1+p^2),\quad v_s/v=p^2/2+Er/v^2.
```

The perturbation of the constant linear equation in $`(\theta-\theta_*,p)`$ has arbitrarily small relative norm on the tail. The growing and decaying projections integrated respectively from a fixed upper endpoint and from $`-\infty`$ give decay $`O(r^{\rho-\epsilon})`$ for every small $`\epsilon>0`$. For clarity, with the perturbation matrix frozen along this solution the two integral norms in the weighted supremum norm are bounded by a constant times its supremum times $`1/\epsilon+1/(2\rho+1/2-\epsilon)`$. The same contraction in the bounded norm identifies the solution. Thus $`J=V_*+2Er+o(r^2)`$ and the energy is read. For a changing line shape the collinear reconstruction now identifies the motion.

For a fixed shape we must distinguish the Euler values. This follows by a rearrangement on the physical line. Write $`w_i=m_jm_k`$ for an edge, $`a,b`$ for adjacent gaps, $`c=a+b`$ for the long one, and $`f(d)=d^2/2+1/d`$. Minimize

```math
       w_a f(a)+w_b f(b)+w_c f(c).
```

Minimizing scale first gives $`(3/2)M_{\rm tot}^{1/3}(V_*/G)^{2/3}`$ at the optimum over shapes. There $`a,b<1<c`$ by the two stationarity equations and strict convexity. **Moving a strictly heavier weight from the long edge to an adjacent edge strictly lowers the minimum.** Suppose $`w_c>w_a`$. When $`f(a)\le f(c)`$ just swap the weights. In the equality case the derivative in $`b`$ becomes nonzero. When $`f(a)>f(c)`$ choose $`a'\in(a,1)`$ and $`c'>c`$ with $`f(a')=f(c)`$ and $`f(c')=f(a)`$. At equal function values the left branch has greater absolute slope, since $`d(f'^2)/df=2 f''`$ and $`f''`$ strictly decreases. Hence $`a'-a<c'-c`$. Try the swapped weights with gaps $`a',b`$. The new long gap lies in $`(c,c')`$, giving a strict improvement. The order of the three Euler values is therefore the order of the long-edge weights, with ties precisely from equal masses. This settles fixed shapes, since radial motion is observed.

## Two distortions of an equilateral triangle

Work now at the equilateral limit and set $`F=J/\kappa-1`$, $`e=E/\kappa`$. Use the unit shape sphere with kinetic metric one quarter of the round metric, as in the [ejection chart](ejection_chart.md). Choose either orientation by reflection. Write a point of this sphere as $`P g+e_1x+e_2y`$, where $`P`$ is the equilateral point, $`e_1,e_2`$ an orthonormal tangent frame, $`u=(x,y)`$, $`g=\sqrt{1-|u|^2}`$. The normalized squared lengths (unit value at the pole) and the potential are

```math
 d_i^2=\frac{W|q_j-q_k|^2}{M_{\rm tot}r^2}=1+\ell_i\cdot[u+C(g-1)],
 \quad w_i=\frac{m_jm_k}W,\quad
 V(u)=\mathcal U/\kappa=\sum_i w_i/d_i.
 \tag{Y2}
```

Here and below $`i`$ indexes the three edges. The $`\ell_i`$ form an equilateral triangle with center $`-C`$, weighted barycenter zero, and $`|\ell_i|^2=1-2C\cdot\ell_i`$.

To check this description, choose a planar complex equilateral representative and let $`t_i`$ be the three unit complex numbers given by twice the edge angles, separated by $`120^\circ`$. Write $`d=\sum w_i t_i`$, $`l=\sqrt{1-|d|^2}`$. The deformation $`z\mapsto z+\eta\bar z`$ has relative squared-length derivatives $`2t_i\cdot\eta`$. Unit mass normalization subtracts $`2d\cdot\eta`$. The length of the horizontal deformation on the unit mass sphere is $`l|\eta|`$ by subtracting its projections on the original representative and its rotation by $`90^\circ`$ (their combined squared length is $`|d|^2|\eta|^2`$ by the pairwise mass formula). The round length on the shape sphere is twice this. Thus in a suitable tangent frame $`\ell_i=(t_i-d)/l`$, $`C=d/l`$. Each squared length is affine on the sphere with minimum zero. Its coefficient along $`P`$ is consequently $`(1-|\ell_i|^2)/2=C\cdot\ell_i`$. This proves (Y2), including after any change of tangent frame.

In a principal frame the weighted second moment of the $`\ell_i`$ is $`\mathop{\mathrm{diag}}\nolimits(q,Q)`$ with $`0<q\le Q`$, $`q+Q=1`$. Equality of the eigenvalues occurs precisely for equal masses. Indeed after rotating $`t_i`$ to cube roots of unity, a zero centered complex second moment says $`\bar d=d^2`$, forcing $`d=0`$. For unequal eigenvalues put $`D=q-Q`$ and $`C=(X,Y)`$. Writing tangent vectors as complex numbers, at all three vertices

```math
 \ell^2=D-2C\ell+\xi\bar\ell,\qquad
 \xi=2(QX+{\rm i}qY)/D,\qquad
 (3-4q)X^2+(4q-1)Y^2=D^2.                         \tag{Y3}
```

In fact $`(\ell+C)^2=\xi\overline{\ell+C}`$ with $`|\xi|^2=1+|C|^2`$ by the equilateral geometry. Take the weighted mean for the constant. Multiplying the real and imaginary parts by each coordinate, using $`|\ell|^2=1-2C\cdot\ell`$ and equating the two expressions for each mixed third moment gives the formula for $`\xi`$. Its norm gives the last identity. When $`X=0`$ the reflection $`x\mapsto-x`$ preserves the weighted triangle, since $`\xi`$ is imaginary, the center is fixed, and barycentric weights are unique. The same holds for $`y\mapsto-y`$ when $`Y=0`$. These reflections realize permutations of equal masses, with the physical orientation restored if necessary.

The quadratic term of $`V`$ is $`3(qx^2+Qy^2)/8`$. For $`q<Q`$ its four cubic coefficients $`16V_{ij}`$, in order $`30,21,12,03`$, are

```math
 qX(4-5Q/D),\quad QY(-6-15q/D),\quad
 qX(-6+15Q/D),\quad QY(4+5q/D).
 \tag{Y4}
```

These follow by expanding (Y2) with (Y3). Except for the reflections, the only zeros are $`V_{21}`$ at $`q=2/9`$ and $`V_{03}`$ at $`q=4/13`$. For equal masses the cubic is a nonzero multiple of $`\mathop{\mathrm{Re}}\nolimits(x+{\rm i}y)^3`$ in a frame with a vertex on the real axis.

## An expansion that permits logarithms

Use $`s=\log r`$ and subscripts $`s`$ for differentiation, $`k=er`$, $`M=v^2/(2\kappa)-1`$. The energy and the equations for the radius and shape give

```math
\begin{split}
  M_s+M &=F=V-1+2k,\qquad k_s=k,\\ (1+M)(u_{ss}+u_s/2)+M_su_s/2+4(V+k-1-M)u
      &=2(\mathrm{Id}-uu^t)\nabla V .
\end{split}                                                        \tag{Y5}
```

Indeed in (S5) the sphere velocity in blown-up time is $`v`$ times its $`s`$ derivative, and the normal acceleration coefficient in this normalization is $`4(V+k-1-M)`$. The gradient on the right is taken in the projected coordinates before multiplication by the inverse round metric.

The two shape exponents $`a\le b`$ satisfy

```math
   a(a+1/2)=3q/2,\qquad b(b+1/2)=3Q/2,\qquad 0 < a\le b<1.
```

The complete state of this germ, up to the physical symmetries, is specified by three real numbers $`A,B,e`$. To any required finite order it has an ordinary power expansion in

```math
       z=A r^a,\qquad w=r^b(B+c A^n\log r),\qquad k=er.
       \tag{Y6}
```

The logarithmic term is present only if $`b=na`$ for an integer $`n\ge2`$ and the corresponding coefficient is nonzero. The shape has linear part $`(z,w)`$ and no pure $`k`$ terms.

Here are details ensuring that this use of formal coefficients loses no solutions. In (Y5) the linearization in $`(u,u_s,M,k)`$ has positive exponents $`a,b,1`$ and negative exponents $`-1/2-a,-1/2-b,-1`$. All solutions tending to the origin as $`s\to-\infty`$ lie on the analytic unstable graph. This follows by the two projection integrals of the [direct analyticity proof](direct_pair.md), with the same small complex ball contraction. The graph has coordinates $`(u,k)`$ and $`u=0`$ is invariant at all $`k`$, by the radial solution. Keep $`k`$ unchanged. By a polynomial change tangent to the identity eliminate nonlinear terms in the first two equations one degree at a time through degree $`N-1`$. The divisors on monomials are $`ia+jb+l-a`$ or $`ia+jb+l-b`$, for nonnegative integer powers $`(i,j,l)`$. There are no pure $`k`$ terms. The only possible zero divisor is the $`z^n`$ term in the $`w`$ equation. Set its coordinate change coefficient to zero, retaining $`c z^n`$ in the equation. The construction respects all sign and permutation symmetries.

In these coordinates the norm of a sufficiently far tail is $`O(e^{(a-\epsilon)s})`$ by the linear part and a small relative error. Choose $`N`$ with $`L=N(a-\epsilon)`$ greater than both the desired order and 2. The residual vector field is $`O(e^{Ls})`$. Integrating first for $`z`$, then for $`w`$, gives (Y6) with errors $`O(e^{Ls})`$ in each coordinate, since $`z^n-A^ne^{nas}=O(e^{(L+(n-1)a)s})`$. Thus we may compare powers of $`r`$ with polynomial coefficients in $`\log r`$ to any finite order. Higher degree changes leave $`A,B`$ unchanged once the truncation order exceeds all relevant divisors and exponents. If the constants coincide, the two states differ by $`O(e^{Ls})`$ on this graph. The forward flow there has Lipschitz bound $`\exp((1+\epsilon)(s_0-s))`$ to a fixed sufficiently negative $`s_0`$, by the diagonal linear part. Sending $`s\to-\infty`$ proves equality. The clock follows from $`v>0`$, and the horizontal lift from the shape with zero angular momentum is unique up to a fixed rotation.

Write the analytic expansion to the chosen degree of $`F`$ in these coordinates. Its pure $`k`$ part is $`2k`$, all other terms have at least two factors from $`z,w`$, and the quadratic shape term is $`3(qz^2+Qw^2)/8`$. Outside the quadratic resonance $`b=2a`$, the coefficients of $`z^iw^j`$, $`i+j=3`$, are

```math
    C_{ij}=V_{ij}\left(1+
    \frac{i a(a+1/2)/(\lambda-2a)+j b(b+1/2)/(\lambda-2b)}
         {\lambda+1/2}\right),\qquad \lambda=ia+jb .             \tag{Y7}
```

Terms with zero numerator in the individual fractions are omitted. Indeed $`2\nabla V_3`$ supplies the quadratic forcing in (Y5) at $`k=0`$. For a forcing exponent $`\omega`$ the linear inverse in the first equation divides by $`(\omega-a)(\omega+a+1/2)`$, and likewise for $`b`$. Substitution into the quadratic potential gives (Y7). The multipliers for $`30,21`$ are

```math
       \frac{4(3a+1)}{6a+1},\qquad
       \frac{4a^2(2a+b+1)}{b(2a-b)(4a+2b+1)}.
```

Interchange $`a,b`$ for $`03,12`$. None vanishes. At $`b=2a`$ the pure slow cubic still has the displayed multiplier, and
$`c=2V_{21}/(2b+1/2)`$ follows by applying the fast linear equation to $`r^b\log r`$. This coefficient is nonzero unless $`Y=0`$.

## Separating the two directions

When $`q=Q`$, $`a=b>1/2`$. The coefficients at powers $`1,2a,3a`$ give $`e`$, the squared amplitude, and the cubic form of the amplitude. On each nonzero circle the last form determines the angle modulo the dihedral group of the three equal masses. This includes all directions on reflection axes.

Suppose $`q<Q`$. We first treat $`2a\ne1`$. The coefficient at $`2a`$ gives $`A^2`$. No unknown fast amplitude can contribute at or below power one, since
$`2b>1`$, $`2a+b>1`$ and the quadratic term has no cross term. The second inequality follows from $`1-b=a(a+1/2)/(b+3/2)<a`$. If $`3a<1`$ and $`A\ne0`$, the first cubic gives the sign of $`A`$ whenever $`X\ne0`$. All slow terms through power one can then be subtracted to recover $`e`$, even if there are many such powers. If $`3a>1`$ or $`A=0`$, the energy is immediate after any earlier quadratic. The exceptional mixing $`3a=1`$ is resolved below.

For $`3a>1`$ the term at $`3a`$ gives the sign unless $`X=0`$ or $`3a=2b`$. Energy corrections to the slow quadratic have exponent at least $`2a+1>3a`$. In the coincidence $`3a=2b`$ and $`A\ne0`$, if $`Y\ne0`$ read $`C_{21}A^2 B`$ at $`2a+b`$ first. No fast square or pure slow term has this exponent, since $`b=3a/2<1`$. Then subtract the fast square at $`3a`$. If $`Y=0`$, reflection makes all terms even in $`B`$. At $`4a`$ the only possibly different terms for opposite signs of $`A`$ are $`C_{12} A B^2`$ (the pure $`A^4`$ terms agree). Here $`a=(\sqrt{337}-5)/26`$ is irrational, so no energy terms enter, and $`X\ne0`$. Opposite signs would require both fast squares to be zero, already impossible at $`3a`$.

It remains to read $`B`$ with $`e,A`$ fixed up to symmetry.

* If $`Y=0`$, all terms are even in $`B`$, the logarithm is absent, and the first difference can be read from the fast square at $`2b`$.
* If $`Y\ne0`$, $`A\ne0`$ and $`b<2a`$, use the fast square at $`2b`$ and then $`C_{21}A^2B`$ at $`2a+b`$. The latter has $`C_{21}\ne0`$ in this range. In comparing two histories, terms depending only on $`A,e`$ always cancel. Terms involving two fast factors of higher degree have exponent at least $`2b+a>2a+b`$.
* At $`b=2a`$, $`A\ne0`$, $`Y\ne0`$, the coefficient of $`\log r`$ at $`2b`$ in the fast square reads $`B`$ after subtracting known terms. In particular the resonant cubic $`z^2w`$ can contribute only a **known** logarithmic coefficient.
* If $`b>2a`$ and $`A\ne0`$, the first term depending on $`B`$ is $`C_{21}A^2B`$ at $`2a+b`$, unless $`q=2/9`$ or $`Y=0`$. A higher resonance can add a known logarithm there. At $`q=2/9`$, $`a=(\sqrt{57}-3)/12`$, $`b=(\sqrt{177}-3)/12`$. The numbers $`1,a,b`$ are rationally independent, so the coefficients at $`2b,3b`$ isolate the fast square and its nonzero cubic when $`Y\ne0`$.
* If $`A=0`$, use $`2b`$ then $`3b`$, since $`2b+1>3b`$. The one further exception when $`Y\ne0`$ is $`q=4/13`$.

Resolving the three exceptional spectra will complete the proof.

## Three exceptional spectra and exact arithmetic

For reproducibility here is a coefficient rule for all the arithmetic below. Use a formal variable $`Z=A r^a`$ or $`B r^b`$ on a single mode of exponent $`\rho=a`$ or $`b`$. Set $`k=\eta Z^\mu`$ if specified, and otherwise zero. In (Y5) use $`\partial_s=\rho Z\partial_Z`$. Start with the appropriate coordinate equal to $`Z`$ at first order, the other zero. To find the term at degree $`i\ge2`$ take the residual (right minus left) of the second line with the current coefficients zero, and divide its two entries by

```math
    i\rho(i\rho+1/2)-3q/2,\qquad i\rho(i\rho+1/2)-3Q/2
```

respectively. In this rule $`M_j=F_j/(1+j\rho)`$ where $`F_j=[Z^j]F`$. Only lower $`M_j`$ are needed. All required divisors are nonzero. Terms with zero amplitude can be evaluated by polynomial extension.

To avoid radicals in the edge variables use the three-dimensional algebra of functions on the vertices $`\ell=(l_1,l_2)`$. Its basis is $`1,l_1,l_2`$, and the mean is the constant coefficient. Products follow from (Y3) and $`|\ell|^2=1-2C\cdot\ell`$. In particular put $`\xi=h+{\rm i}j`$. Then

```math
\begin{split}
 l_1^2&=q+(-2X+h/2)l_1+(j/2)l_2,\\ l_1 l_2&=(-Y+j/2)l_1+(-X-h/2)l_2,\\ l_2^2&=Q-(h/2)l_1+(-2Y-j/2)l_2 .
\end{split}
```

For $`L=\sum_i w_i\ell_i/d_i^3`$ the right side of (Y5) is $`-L+u[(u+gC)\cdot L]`$. All coefficients can now be generated using only sums, products and scalar division. See the [exact verifier](../../checks/research/verify_collapse_inertia.py).

**Slow cubic at the energy power.** At $`a=1/3`$ we have $`q=5/27`$ and $`b=(\sqrt{185}-3)/12`$. For $`A\ne0`$ use $`\rho=a`$, $`\mu=3`$, $`\eta=e/A^3`$. No fast term contributes to a pure slow power. The rule gives

```math
 F_3=2\eta+445X/1377,\qquad
 F_5=-10(9639\eta-1762336X^3+4559X)/3383289.
```

If the same record came from opposite signs of $`A`$, then $`F_3`$ and $`F_5`$ evaluated at the two values of $`\eta`$ would each sum to zero. Eliminating their sum of parameters requires

```math
           10X(3524672X^2-6003)/3383289=0.
```

But $`X^2\ge D^2/(3-4q)=289/1647`$ by (Y3). Thus the sign and energy are determined.

**Slow square at the energy power.** At $`a=1/2`$ we have $`q=1/3`$, $`b=(\sqrt{17}-1)/4`$. When $`X\ne0`$, the isolated slow cubic gives $`A`$ directly, and then the energy follows. If $`X=0`$, put $`U=A^2`$ and write $`H=2e+U/8`$ for the observed coefficient at power one. The pure slow calculation at $`\rho=a`$, $`\mu=2`$, $`\eta=e/U`$ gives the coefficients in the record at powers two and three, free of fast terms since $`b`$ is irrational,

```math
 \frac{-3U(8H-83U)}{640},\qquad
 \frac{U(62208H^2-1086696HU+2959213U^2)}{4838400}.
```

If two distinct nonnegative values $`U,V_0`$ agree in the first, $`8H=83(U+V_0)`$. Substitution in the divided difference of the second gives

```math
 -\frac{1619150U^2+6197513UV_0+1619150V_0^2}{4838400}<0.
```

This includes zero amplitude. Thus $`A`$ is recovered up to reflection and the energy follows. Use the fast-mode tests above.

**Invisible fast cubic.** Take $`q=4/13`$, $`A=0`$, $`Y\ne0`$. The fast exponent $`b`$ is the positive irrational root of $`26b^2+13b-27=0`$. No energy term can interfere with any pure fast power. Compute $`F_5/Y,F_7/Y`$ with $`\rho=b`$, $`k=0`$, eliminating $`Y^2`$ by (Y3). These are polynomials of degrees two and four in $`X`$ over $`\mathbb Q(b)`$. One short certificate of coprimality is obtained by reducing the final coefficients (written in the basis $`1,b`$) modulo 17 and sending $`b`$ to 15. The denominators are units, and the two reductions are

```math
          X^2-8,\qquad -5X^4-6X^2+5.
```

The second has remainder $`-6`$ on division by the first. Both degrees survive, so the original resultant is nonzero. At least one odd term separates the signs of $`B`$. This proves Theorem Y. $`\square`$
