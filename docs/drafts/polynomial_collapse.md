# How much work to find a direct collapse?

[Subject index](README.md#computing-the-motion-of-a-triangle) · [Reader’s guide](../Motion.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

<details>
<summary>Definitions and results used below</summary>

* [BH · Minimum separation during a direct fall](direct_scales.md)

</details>

Suppose we know the positions of the masses and want to choose the velocities for a total collision. The triangle could be very thin. The masses could differ by many orders of magnitude. We give a polynomial bound, charging the number of **bits** in these data. The construction requires no promise of successful shooting.

**Proposed theorem BJ.** Take ordinary noncollinear Cartesian positions in the plane or space, positive masses and $`G`$, and a prescribed center velocity. Choose one of

1. a positive duration $`T`$,
2. a nonnegative centered energy,
3. a nonnegative initial contraction $`D=-\dot I/2`$.

For rational input of total length $`B_0`$, one can compute the unique direct launch and the duration to absolute error $`2^{-n}`$ in polynomial bit work in $`1+B_0+n`$. One can also return a continuous piecewise polynomial approximation, with rational coefficients, of all three positions on the **entire** time interval in elapsed fraction, to that uniform error. One can enclose velocities at a given rational elapsed fraction strictly below one, charging its bit length. The cost includes finding the trajectory. There is no parameter for the number of steps in an unknown orbit.

For fixed time there are further results with collinear or coincident positions at the prescribed end. They concern **minimizers** and are given below. The open segment of a direct fall has no intervening line-up. These statements do not count solutions with earlier line-ups and do not decide equality of a supplied real velocity with the computed one.

The proof gives an algorithm with large constants. The working solver based on [direct trial paths](../../checks/src/direct_collapse.py) and the rational action test uses faster proposals with a finite resource limit. The ellipsoid search proved below is a complexity construction. No assertion that this search would be competitive in elapsed time is intended.

## Normalization

Use ejection time and the two-edge matrix notation of the direct variational argument. Rescale the duration to one, replacing $`G`$ by $`T^2 G`$. The resulting action is the original action multiplied by $`T`$. Use $`H`$ for the terminal Gram matrix, $`B`$ for the two-edge mass matrix, $`C=B^{-1}`$, $`\ell_i`$ for the three edge covectors, $`c_i`$ for the three positive potential coefficients, and $`W(H)`$ for the unit-duration minimum. Write $`\langle P,Q\rangle=\mathop{\mathrm{tr}}\nolimits(P^t Q)`$. In this section *controlled* means at most $`2^{O(B_0+1)}`$ in magnitude. Constants in this notation are absolute. A positive quantity bounded below by the reciprocal of a controlled number will be called separated. For the fixed-time proof a positive definite rational $`H`$ can also be supplied directly.

The norms of $`B,C,H,H^{-1}`$, the coefficients $`c_i`$ and their inverses are controlled, by rational arithmetic in fixed dimension. The path $`t^{2/3} X_1`$ for endpoint $`X_1`$ gives

```math
          W(H)\le U_*=\tfrac23\mathop{\mathrm{tr}}\nolimits(BH)+3 V(H).
                                                                    \tag{BJ1}
```

Thus the kinetic integral and the maximum size are controlled. The energy is bounded in absolute value by the action. The terminal velocity follows from energy and the endpoint gaps. The terminal rate $`S_*(1)`$ in $`\dot X=X S_* C`$ is controlled since $`H`$ is positive definite. The exact Gram curve $`F_*=X^tX`$ has

```math
                   F_*(t)\succeq a_* t^2\mathrm{Id}                \tag{BJ2}
```

for separated $`a_*>0`$. In fact $`Y=XB^{1/2}`$ has $`\dot Y=YP`$ with $`P\preceq\mathrm{Id}/t`$. Therefore $`YY^t/t^2`$ decreases on the fixed physical two-plane, and at $`1`$ it has separated least eigenvalue there.

## Two convex tests on polynomials

Let $`\delta\in(0,1/4)`$ be dyadic. Use piecewise polynomials with rational coefficients and rational knots. Require a continuous symmetric rate $`S`$ on $`[0,1]`$. With three scalar functions $`b_i`$ the lower test is

```math
 \begin{split}
   b_i&\ge0,\qquad
     -\dot S-SCS-\sum_i (b_i^3/c_i^2)\ell_i\ell_i^t\succeq0,\\ L_0(H)&=\tfrac12\langle S(1),H\rangle+
                        \tfrac32\sum_i\int_0^1 b_i\,dt .
 \end{split}                                                        \tag{BJ3}
```

Impose inequalities on every closed cell, with its own derivatives and scalar polynomials. Integrate the kinetic square and use

```math
             c_i/\sqrt{x}+b_i^3 x/(2c_i^2)\ \ge\ 3 b_i/2 .
```

For every admissible $`X`$ with the specified endpoint this gives

```math
 {\cal A}(X)-L_0(H)\ \ge\ \tfrac12\int_0^1\|\dot X-X S C\|_B^2\,dt.             \tag{BJ4}
```

Only $`S`$ has to agree at the nodes. The lower value is affine in the terminal Gram, valid also at any other endpoint with the same mass and gravity data.

For the upper test use a continuous symmetric matrix $`F`$ on $`[\delta,1]`$ with $`F(1)=H`$, and scalar functions $`y,u_i`$. Put $`d_i=\ell_i^t F\ell_i`$ and $`\mathcal L_F(Z)=CZF+FZC`$ on symmetric matrices. Require

```math
 \begin{split}
 F&\succeq\epsilon\mathrm{Id},\quad
 u_i\ge\epsilon,\quad d_i\ge c_i^2/u_i^2,\\ 4y&\ge\langle\dot F,{\cal L}_F^{-1}\dot F\rangle ,\\ U_0&=\int_\delta^1(y+\textstyle\sum u_i)\,dt+
        \tfrac{2}{3\delta}\mathop{\mathrm{tr}}\nolimits(B F(\delta))
                           +3\delta\textstyle\sum u_i(\delta).
 \end{split}                                                        \tag{BJ5}
```

Here $`\epsilon>0`$ will be small. The matrix inverse is positive for the trace inner product. The inequality for $`y`$ is a linear matrix inequality by the Schur complement. In rational symmetric basis matrices $`Z_j`$, its lower block has entries $`\langle Z_j,{\cal L}_F Z_k\rangle`$ and the off-diagonal column is $`\langle Z_j,\dot F\rangle`$. The other diagonal entry is $`4y`$. The functions $`u\mapsto c_i^2/u^2`$ are convex on the required half-line. The lower test is convex since $`SCS`$ is matrix convex and $`b^3`$ is convex for $`b\ge0`$. Thus a gap requirement $`U_0-L_0\le e`$ gives a convex feasibility problem with a linear last inequality.

To verify the upper bound, on each cell solve $`\mathcal L_F Z=\dot F`$ and lift by $`\dot X=X Z C`$ from the prescribed endpoint, starting at time 1. Uniqueness of the linear Gram evolution gives $`X^t X=F`$. The kinetic term equals the right side of the $`4y`$ inequality divided by four. On the remaining tail use $`(t/\delta)^{2/3}X(\delta)`$. This gives the last two terms by (BJ1) on that interval. It proves $`L_0\le W\le U_0`$.

## Why a polynomial number of coefficients suffice

Take an integer $`p\ge4`$ and $`\delta=2^{-p}`$. Use a dyadic mesh down to length $`\delta`$ at both ends of $`[0,1]`$. Use $`[0,\delta]`$, $`[2^j\delta,2^{j+1}\delta]`$ up to $`1/2`$ and their reflections. Split each of these into $`p`$ equal parts. Omit $`[0,\delta]`$ for the upper test. For both tests take degree at most $`p^2`$ on each small cell in its local coordinate $`z\in[0,1]`$. For continuous entries use the straight line joining the two node variables plus $`z(1-z)`$ times a polynomial of degree at most $`p^2-2`$. Freeze the required endpoint variables. Use ordinary power coefficients for all free polynomials. Bound the absolute value of each variable by $`2^{p^2}`$ and take $`\epsilon=2^{-p^2}`$.

We claim that for gap $`e=2^{-j}`$ the feasible set contains a Euclidean ball of radius $`2^{-p^2}`$ in this variable space once $`p`$ exceeds a sufficiently large absolute multiple of $`1+B_0+j`$. The argument has four steps.

**1. A lower trial without a singular endpoint.** The exact rate and $`b_{*,i}=c_i/r_i`$ give equality in the lower constraint for $`0<t<1`$. Their integral and terminal term give $`W`$ by completing the square. The lower endpoint product vanishes by finite kinetic action and the Riccati bound. Put $`v=\delta+(1-2\delta)t`$, $`a=1-2\delta`$. Use

```math
                S=a S_*(v),\qquad b_i=a^{2/3}b_{*,i}(v).
```

The matrix equality persists. The new integral has multiplier $`a^{-1/3}`$ on the shortened interval. By (BH1) the omitted integrals are at most a controlled constant times $`\delta^{1/3}`$. The terminal term loses at most a controlled constant times $`\delta`$, since $`S_*(1-\delta)\succeq S_*(1)`$ and $`S_*(1)\preceq B`$. Now multiply $`S`$ and all $`b_i`$ by $`1-\delta`$. This costs at most $`\delta W`$ since the current lower test is feasible. The resulting matrix slack dominates

```math
    ((1-\delta)-(1-\delta)^3)
             \sum_i (b_i^3/c_i^2)\ell_i\ell_i^t
```

using the unshrunk $`b_i`$. Since the maximum size is controlled, its smallest eigenvalue is at least $`2^{-O(B_0+p)}`$. The scalar constraints have the same room.

**2. An upper trial.** On $`[\delta,1]`$ take $`F=F_*`$ and use the exact kinetic and potential entries plus $`\delta`$ in $`y,u_i`$. Integration of (BH4) from $`\delta`$ to 1 shows

```math
             r_i(\delta)\le \delta r_i(1)
                   +C_1(GM)^{1/3}\delta^{2/3}.
```

This and (BH1) bound the extra cost in (BJ5) by a controlled constant times $`\delta^{1/3}`$. All entries and their first derivatives on this interval have magnitude at most $`2^{O(B_0+p)}`$ when $`p`$ is sufficiently large. Indeed (BH1) gives this away from $`1`$ up to $`1-\delta`$. At $`1`$ the terminal data and inverse gaps are controlled. The ordinary Newton field on a ball of separated radius has controlled size and derivative, so the ordinary solution extends to a complex disk about $`1`$ of separated radius. This covers the last $`\delta`$. By (BJ2) the positive matrix and operator lower bounds are at least $`2^{-O(B_0+p)}`$. The scalar inequalities have this much slack by the added $`\delta`$ and the bounds on $`u_i,c_i`$ and their reciprocals. The Schur complement gives the same conclusion for the block inequality, since its triangular elimination factors and their inverses cost at most $`2^{O(B_0+p)}`$.

**3. Approximation on each cell.** The entries of both trials extend holomorphically from each underlying dyadic interval to disks of a fixed fraction of its length about every real point in it, with upper bounds $`2^{O(B_0+p)}`$. For the lower trial apply Theorem BH after the affine shift, using its matrix conclusion for $`P=C^{1/2}S_*C^{1/2}`$. For the upper one use the same theorem and the ordinary terminal disk. Complex kinetic energies and squared lengths here use bilinear products. After subdivision into $`p`$ parts, every cell has such an extension to $`|z|<4`$ in its local coordinate for all sufficiently large $`p`$. Taylor truncation about zero through degree $`p^2`$, with a linear endpoint correction for the continuous entries, has error in value and first physical derivative at most

```math
                       2^{O(B_0+p)}\,2^{-p^2}.
```

Indeed inverse cell lengths are at most $`p2^p`$, and differentiating the geometric tail costs only a polynomial factor. The coefficients in the chosen basis are at most $`2^{O(B_0+p)}`$. Division by $`z(1-z)`$ after subtracting endpoint interpolation takes partial sums.

**4. Room in coefficient space.** Perturbing any coefficients by at most $`2^{-p^2}`$ preserves the preceding error estimate with adjusted constants. Every inequality changes in norm by at most another $`2^{O(B_0+p)}`$ times the perturbation in values and first derivatives, using the Schur matrix and the lower bounds on the scalar denominators. The same holds for both linear objectives, including $`1/\delta`$. This preserves the strict inequalities. The original gap between the two analytic trials was at most $`2^{O(1+B_0)}2^{-p/3}`$. Taking the indicated multiple large makes the total gap strictly less than $`2^{-j}`$ with room for the entire ball.

## A search using only polynomial bit work

We include details of the separation and precision issues in the optimization step. Related general references are [Grötschel, Lovász and Schrijver on separation and the ellipsoid method](https://www.zib.de/userpage/groetschel/pubnew/paper/groetschellovaszschrijver1981a.pdf#page=9) and [Sagraloff on real root isolation](https://arxiv.org/abs/1011.0344).

Given rational variables, first check the coefficient box and linear requirements. For the univariate inequalities, test scalar signs first, then clear positive denominators. Check matrix positivity by all principal minors. Matrix sizes are fixed, the degrees are $`O(p^2)`$, and all coefficients have polynomial bit lengths in $`B_0,p,j`$ and the bit length of the query. Each negative value can be witnessed at a rational point of polynomial bit length. For instance isolate the roots of the square-free part, including 0 and 1 in the partition, and sample between distinct roots. One can multiply by $`z(1-z)`$ before taking the square-free part and use disjoint strict isolating intervals. Identically zero polynomials and endpoint tests are immediate. Rational univariate gcd and real root isolation have polynomial bit cost. For a failed matrix test at the rational point, symmetric elimination gives a rational vector witnessing a negative quadratic form. Test $`b_i\ge0`$ before using the matrix in (BJ3), and $`u_i\ge\epsilon`$ before the potential inequality. At these rational points a separating hyperplane is obtained by linearizing the violated scalar convex inequality, including the negative of the offending quadratic form in (BJ3). No linearization of a determinant is used. A zero gradient in a strictly violated convex inequality excludes feasibility.

For completeness, a rational ellipsoid implementation suffices here. In dimension $`m\ge2`$ start with a ball of radius $`R=m2^{p^2}`$. Represent an ellipsoid by the points $`c+Q^{1/2}z`$ with $`|z|\le1`$, for positive definite $`Q`$. Query the center. For a cut retaining $`a^t(x-c)\le0`$ use

```math
 \begin{split}
 v&=Qa/\sqrt{a^t Q a},\qquad c'=c-v/(m+1),\\ Q'&=\frac{m^2}{m^2-1}\left(Q-\frac{2vv^t}{m+1}\right).
 \end{split}
```

In unit-ball coordinates with first axis in the cut direction, substitution for first coordinate in $`[-1,0]`$ proves enclosure. The volume ratio is

```math
 \frac{m}{m+1}
       \left(\frac{m^2}{m^2-1}\right)^{(m-1)/2}
                         \le \exp(-1/(2(m+1))).
```

Here $`Q'`$ is rational. Put $`\eta=1/(100m^2)`$ and take
$`N=12m(m+1)(p^2+m+1)`$ cuts as a cap. Each exact update has
$`Q/4\preceq Q'\preceq 2Q`$. Retain a lower bound $`\ell=4^{-N}`$ for all new least eigenvalues. Round the center within Euclidean error $`\eta\sqrt{\ell}`$ and the symmetric matrix within operator error $`\eta\ell/2`$, using a sufficiently fine common dyadic grid. Add $`\eta\ell\,\mathrm{Id}/2`$ to the rounded matrix and multiply by $`(1+\eta)^2`$. The uninflated adjusted matrix lies between $`Q'`$ and $`(1+\eta)Q'`$. The inflation absorbs the center error by the triangle inequality in the new ellipsoid norm. The net volume ratio is at most $`\exp(-1/(3(m+1)))`$. After $`N`$ cuts the enclosing volume would be smaller than that of a ball of radius $`2^{-p^2}`$. All stored magnitudes have logarithms $`O(N+\log R)`$ from the matrix bounds and center shifts. The grid and all intermediate rational operations, including approximating the single square root in the center, have polynomial bit cost. Dimension one uses bisection.

Double $`p`$ from 4 after any unsuccessful capped search. A returned point is tested exactly. The interior ball proved above ensures termination after polynomial work. In particular no numerical lower bound for the complex disk constant in Theorem BH has to be supplied to this search.

## Accuracy of the initial velocity

For a symmetric increment $`A`$ with $`\Lambda\|A\|\le1/2`$, $`\Lambda\ge\|H^{-1}\|`$, we have

```math
 0\le W(H+A)-W(H)-\tfrac12\langle S_*(1),A\rangle
                         \le 3W(H)\Lambda^2\|A\|^2.               \tag{BJ6}
```

Use the Frobenius norm. The lower estimate is the direct supporting plane. For the upper estimate work in the terminal plane. Multiply the minimizing path on the **left** by the positive square root of
$`\mathrm{Id}+X_1^{-t}A X_1^{-1}`$. Kinetic energy is affine in the increment. Each potential term is multiplied by $`(1+x)^{-1/2}`$ with $`|x|\le\Lambda\|A\|`$, so the quadratic remainder costs at most $`3x^2`$ times its original value. The linear term must be the support slope by testing both signs.

With gap $`e`$ in the tests, apply the affine lower bound from (BJ3) at $`H\pm h Z`$ for each unit symmetric direction $`Z`$. Thus

```math
        \|S(1)-S_*(1)\|\le 2(e/h+3 U_0 \Lambda^2 h).
                                                                    \tag{BJ7}
```

Taking $`e=2^{-2j}`$ and $`h=2^{-j}`$ gives the required bits with $`j=O(1+B_0+n)`$. One can check this bound directly. In normalized time the desired edge velocities are $`-X_1 S_*(1) C`$. Restore ordinary time and center drift by linear operations. All divisions here have controlled reciprocal size.

## A polynomial description uniform through collision

In fact a good lower trial controls the whole minimizer. Solve the **linear** equation $`\dot Z=Z S C`$ backwards with $`Z(1)=X_1`$. In mass coordinates the generator $`P=C^{1/2}SC^{1/2}`$ satisfies $`\dot P+P^2\preceq0`$. Take $`K\ge\|P(1)\|`$ controlled by (BJ7) and the terminal estimates. The scalar comparison in every unit direction gives

```math
      -\frac{K}{1+K(1-t)}\mathrm{Id}
                 \preceq P(t)\preceq \frac1t\mathrm{Id}.
```

For the lower bound use the scalar differential inequality backwards from time 1. It follows by integrating the norm derivative that any backward propagator in the mass norm has norm at most $`1+K`$. By variation of constants and (BJ4),

```math
                 \max_t\|Z(t)-X(t)\|_B\le(1+K)\sqrt{2e}.          \tag{BJ8}
```

The linear approximation need not vanish at zero. Subtracting $`(1-t)Z(0)`$ at most doubles the error.

This equation also has a polynomial-cost solution. On the open interval $`\|P(t)\|_{\rm op}\le1/d(t)`$. On the closed interval its norm is bounded by the rational coefficient box and the mass constants, of logarithmic size polynomial in the search parameters. Cut the two ends down to dyadic length below the reciprocal of the latter bound. On each dyadic annulus use intervals of length at most the minimum $`d`$ there, and intersect all intervals with the polynomial cells. The integral of $`\|P\|_{\rm op}`$ on each resulting cell is at most one. Successive integration of the polynomial matrix, starting with the terminal constant, gives the ordered integral series on the cell. Terms of order $`k`$ have uniform mass norm bounded by the starting norm divided by $`k!`$. The tail after $`k\ge1`$ is bounded by $`3/(k+1)!`$ times that norm. With $`m`$ cells the amplification of local errors is at most $`\exp(m)`$ times their sum. Polynomially many terms suffice, with the initial matrix size and desired accuracy included. All coefficients can be kept rational. For example on a local unit cell clear the denominators of its input coefficients and scale once. Each integration can use an additional common denominator given by that of the field times the factorial of the new degree. Degrees grow additively, so the accumulated bit lengths over all terms and cells are polynomial. One may use the original edge matrices in the integrations and the mass norm only for estimates.

A velocity at an interior time can be obtained by a difference quotient of the position approximation. From (BH1) the maximum acceleration on an interval of length $`d(t)/2`$ about the query is controlled also by the bit length of the query. Use a sufficiently small dyadic step to bound the first-order truncation error, and enough extra position bits to allow division by that step. This costs only linearly many extra accuracy bits. At the ordinary endpoint use (BJ7). The center motion is affine in time.

## Inverting energy and contraction

For this part keep the actual gravity and set $`u=T^{-1/3}`$, $`z=u^4`$, $`w(z)=W(zH)`$ at duration one. The scaling formulas become

```math
 D=2u^3 w'(z),\qquad E=\tfrac13 u^2(4z w'(z)-w(z)).
                                                                    \tag{BJ9}
```

We need quantitative control on the inverse, including where $`D=0`$.

On any interval where $`z,1/z`$ are controlled, $`w`$ has a quadratic supporting **lower** estimate with separated coefficient. Here are details. Compare the minimizers $`X,Y`$ of two terminal Grams in the indicated range. In the supporting-plane identity the potential remainder bounds a separated multiple of
$`\int\|N-F_*\|^2`$ with $`N=Y^tY`$, since all lengths are bounded above, the second derivatives of $`c_i/\sqrt{d_i}`$ in $`d_i`$ have separated lower bounds and the three length forms span. The kinetic remainder controls $`\int\|\dot Y-Y S_* C\|^2`$ with a separated coefficient. On $`[1/2,1]`$ the true $`S_*`$ is controlled by its value at 1 and the upper Riccati bound. The derivative of $`N-F_*`$ equals

```math
 C S_*(N-F_*)+(N-F_*)S_* C+
       (\dot Y-Y S_* C)^t Y+Y^t(\dot Y-Y S_* C).
```

Consequently its squared integral there is controlled by the two remainders. The endpoint squared norm is bounded by a constant times the sum of the squared integral and squared derivative integral on this last half, by the fundamental theorem of calculus. Since $`\|H\|`$ is separated, the supporting remainder for $`w`$ is at least a separated multiple of the squared $`z`$ difference. In particular $`w'(z_2)-w'(z_1)`$ is at least a separated multiple of $`z_2-z_1`$ when $`z_2>z_1`$. The upper estimate (BJ6) gives controlled Lipschitz constants as well.

We give the two sides of an initial bracket. For $`0<z\le1`$ the trial
$`([t(1-t)]^{2/3}+t\sqrt z) X_1`$ has controlled cost independent of $`z`$. Also $`w`$ has a separated lower bound for every $`z`$, since reaching mass radius one costs at least $`1/2`$ and staying inside it costs at least the minimum shape potential. For sufficiently small separated $`z_0`$, $`w'<0`$ throughout $`(0,2z_0]`$. Indeed if $`w'\ge0`$ then at the normalized endpoint $`D_1=2z w'\ge0`$. The upper bound $`P(1)\preceq\mathrm{Id}`$ and nonnegative trace against the endpoint mass Gram $`z B^{1/2}HB^{1/2}`$ give a controlled bound on the magnitude of a negative eigenvalue of $`P(1)`$ independent of $`z`$. Therefore terminal kinetic energy is at most a controlled multiple of $`z`$, whereas the potential is $`V(H)/\sqrt z`$. This contradicts $`E_1=(2D_1-w)/3\ge-w/3`$ when $`z`$ is too small. Applying the quantitative lower estimate on $`[z_0,2z_0]`$ separates $`w'(z_0)`$ from zero. At the other end $`w(z)\ge z\mathop{\mathrm{tr}}\nolimits(BH)/2`$ and the secant from 1 gives $`w'`$ a separated positive lower bound for sufficiently large controlled $`z`$. Convexity then gives $`w(z)\le w(1)+(z-1)w'(z)`$ for $`z\ge1`$. These bounds place both target crossings between separated and controlled $`u`$ with strict margins of separated size.

For target $`D_0\ge0`$ use the sign of $`2w'-D_0/u^3`$. It increases with a separated lower slope on the bracket. For $`E_0\ge0`$ use $`4zw'-w-3E_0/u^2`$. If it is at least minus half the common positive lower bound for $`w`$, then $`w'`$ is positive and separated, and the secant inequality

```math
       4 z_2 w'_2-4z_1 w'_1-w_2+w_1
                   \ge 3(z_2-z_1) w'_1
```

gives a separated lower slope from that point to the right. Else the energy test is strictly negative by a separated amount. These are sufficient sign estimates. In particular no comparison with an exact zero is needed.

One implementation doubles a bit parameter $`k`$ until $`2^{-k},2^k`$ give the two signs by interval tests with errors below $`2^{-k}`$. At the far left $`w'`$ is bounded above by its negative value at $`z_0`$. At the right the secant bounds apply. Hence $`k=O(1+B_0)`$ suffices. To decrease bracket length, test its two trisection points with successively increased precision until at least one test is strict. One point is at least a sixth of the current length from the zero. The secant estimates imply polynomial cost in the initial length in bits and the number of trisections.

Finally, at a rational $`u`$ inside the bracket obtain (BJ3)–(BJ5) at $`z=u^4`$. For any $`z'`$ in the bracket the same lower trial works at $`z'H`$, and the upper bound after scaling the admissible path is

```math
                  \max(z'/z,\sqrt{z/z'})\,U_0 .
```

These bounds give a uniform gap of at most the original gap plus a controlled multiple of the bracket length, by (BJ7). Apply (BJ7)–(BJ8) throughout the bracket. In the normalized calculation the terminal matrix is $`u^2 X_1`$, and physical positions divide by $`u^2`$. The linear approximation therefore uses the same terminal $`X_1`$ and generator for all the approximated physical paths. The physical launch in edge coordinates is $`-u^3 X_1 S_*(1) C`$. The drift uses $`T=u^{-3}`$. All the error tests can be met with $`O(1+B_0+n)`$ trisections and accuracy bits, increasing them until the displayed bounds give the requested error. This proves Theorem BJ. $`\square`$

## A minimizer at every boundary configuration

**Proposed theorem BK.** At fixed positive duration, allow the specified terminal configuration of the ejection to be collinear, binary, or even zero. The minimum action and a continuous uniform position approximation to a minimizing motion still cost polynomial bit work in $`1+B_0+n`$. The Gram history is unique. All minimizing motions differ by constant orthogonal maps preserving the terminal positions in the center frame. At an ordinary collinear endpoint the same algorithm computes a representative minimizing launch velocity. This assertion does not require deciding if the minimizer itself stays collinear.

There is a useful way to compare actions in the presence of rank loss. The minimum is independent of ambient dimension at least two. Indeed a minimizing motion exists by compactness and has no interior collision by the fixed-time Marchal theorem. It lies in a two-plane. At a noncollinear instant use zero angular momentum and ordinary uniqueness, and if always collinear the line is fixed by angular momentum. Its plane can be carried to the desired one while matching its terminal Gram. If there is an interior line-up, reflecting the prefix there about the line must still give a smooth minimizer, so the whole orbit is collinear. These arguments use only interior regularity. Finite action trials even at coincident endpoints are given by the construction below.

For two minimizing paths $`X,Y`$, put their edge columns in mutually orthogonal planes, each scaled by $`1/\sqrt2`$. This path has Gram $`(F_X+F_Y)/2`$ at every time, and its kinetic cost is the mean of the costs. For action bounded by $`U`$, squared lengths are bounded above by a constant times $`U\|C\|`$. The strict convexity of the three potential terms therefore gives

```math
  W((H_X+H_Y)/2)\le
   \tfrac12(W(H_X)+W(H_Y))-c_0\int_0^1\|F_X-F_Y\|^2\,dt,          \tag{BK1}
```

where $`1/c_0`$ is controlled for controlled $`U`$. For instance use the minimum of $`3c_i/(4R^5)`$ for lengths at most $`R`$, the midpoint factor $`1/8`$, and the smallest singular value squared of the three length forms. For coincident endpoint Grams this proves equality of the Gram histories. At full rank the horizontal lift is unique after fixing the frame at any interior time. At rank one throughout, the line is fixed and a nonzero edge fixes its sign continuously. Thus the physical ambiguity is exactly as stated.

Take $`H`$ on the boundary of the positive cone, and $`H_a=H+a J`$ for rational $`0<a<1`$. Choose $`J=\mathrm{Id}`$ at nonzero $`H`$ and the unit-side equilateral Gram at zero. Fix $`L^t L=J`$. In two extra dimensions append $`\sqrt a\,t L`$ to a path ending at $`H`$. Kinetic cost increases by $`a\mathop{\mathrm{tr}}\nolimits(BJ)/2`$ and potential decreases. In the opposite direction, arrange the terminal columns of the regularized problem as the original columns with extra rows $`\sqrt a L`$. Compress the path into duration $`1-\eta`$, and over the remaining time freeze its original terminal rows and multiply the extra rows by $`(1-s)^{2/3}`$ in the unit fraction $`s`$ of that last interval. Compression increases the cost by at most $`\eta W(H_a)/(1-\eta)`$. The last segment costs at most

```math
           2a\mathop{\mathrm{tr}}\nolimits(BJ)/(3\eta)+3\eta V(J)/\sqrt a .
```

This first gives a controlled trial bound at $`H`$, by taking fixed $`a,\eta`$, since the constructed path can be projected to a plane by minimizing in the larger space first. Finiteness in a plane also follows directly by a collision-free piecewise path between small neighborhoods of the two ends and $`2/3`$ powers for opening any coincident points. With $`\eta=a^{3/4}`$ and $`a`$ sufficiently small we have

```math
                 |W(H_a)-W(H)|\le C_2 a^{1/4}
```

with controlled $`C_2`$. By (BK1), comparing $`H_a,H`$ and $`H_{a/2}`$, the squared Gram difference has integral at most a controlled multiple of $`a^{1/4}`$. Both curves have a controlled Hölder constant of exponent $`1/2`$ by Cauchy–Schwarz and the kinetic bound. If their maximum difference is $`b`$, the difference is at least $`b/2`$ over an interval of length bounded below by a controlled reciprocal times $`b^2`$. Thus

```math
                   \|F_a-F_0\|_\infty\le C_3 a^{1/16}.            \tag{BK2}
```

**Restoring the physical orientation.** Suppose $`H\ne0`$. In mass columns $`Y=X B^{1/2}`$ use terminal representatives $`Y(1)=(B^{1/2} H B^{1/2})^{1/2}`$ and its counterpart for $`H_a`$. Take the orientation of the limiting motion with nonnegative determinant on the interior by reflecting about the terminal line if necessary. Write $`R=\|Y\|_F`$. For the regularized problem $`R(t)\ge t R(1)`$ by (BJ2) and its proof. This passes to the limit by (BK2), giving a separated lower factor since $`H\ne0`$. On $`[\tau,1]`$ use

```math
                   Y/R=O Z,\qquad Z=(Y^t Y)^{1/2}/R,\quad O\in SO(2).
```

This factorization is unique even at rank one, since the rotation is prescribed on a nonzero vector. Both rotations start at the identity when read backwards. The two $`Z`$ paths have uniform difference at most $`C_4 a^{1/32}/\tau`$. Indeed the positive matrix square root is Hölder with exponent $`1/2`$ on the positive semidefinite cone. One proof uses monotonicity from the integral of $`M(M+s\mathrm{Id})^{-1}s^{-1/2}/\pi`$ and compares $`M,N`$ by adding $`\|M-N\|\mathrm{Id}`$ to either. Normalize the resulting roots by their norms.

Each $`Z`$ has total variation at most $`C_5/\tau`$. In two dimensions the formula for a normalized mass matrix $`A=Y/R`$ is

```math
       Z=(A^t A+\det(A)\mathrm{Id})/\sqrt{1+2\det(A)} .
```

On the chosen hemisphere this has bounded derivative. The integral of $`|\dot A|`$ is controlled by the kinetic bound and the radius lower estimate. Write $`J_0`$ for rotation through a right angle. The angle $`\theta`$ of $`O`$ satisfies
$`\dot\theta=-\langle J_0 Z,\dot Z\rangle`$ by zero angular momentum and $`\|Z\|_F=1`$. Subtract the two angle integrals and integrate by parts on the term involving the derivative of the difference. The resulting angle difference is bounded by

```math
        (2+\mathop{\mathrm{Var}}\nolimits Z_0+\mathop{\mathrm{Var}}\nolimits Z_a)
                               \|Z_a-Z_0\|_\infty .
```

These identities hold up to the endpoint by absolute continuity. For example the rotation can be recovered locally using any nonzero column of $`Z`$, so no derivative of an inverse singular matrix is needed.

Consequently the two positions in these representatives differ by at most a controlled multiple of $`a^{1/32}/\tau^2`$ on $`[\tau,1]`$. On $`[0,\tau]`$ use the kinetic bound to obtain a controlled multiple of $`\sqrt{\tau}`$. With $`\tau=a^{1/128}`$ we have uniform error at most $`C_6 a^{1/256}`$. A fixed isometry puts the limiting terminal line in its prescribed place. For $`H=0`$ each regularized minimizer with equilateral endpoint is homothetic. Indeed a constant equilateral orientation with the same mass radius minimizes both the angular cost and the shape potential. The same replacement holds at $`H=0`$. Choose the same orientation in both problems and apply (BK2) directly to the squared radii.

All constants used in these inequalities admit computable upper bounds by the displayed estimates with only $`O(1+B_0)`$ bits in their logarithmic scales. The approximating terminal square roots are needed only to place a linear solution after the rational Gram calculation, and have fixed algebraic degree. Take $`a`$ a sufficiently small dyadic with $`O(1+B_0+n)`$ bits and apply Theorem BJ. At an ordinary terminal configuration the energy bound and the nonzero gaps give a controlled speed bound and a separated time interval with bounded accelerations. For example, until any gap halves, bound each body acceleration by $`4GM/r_{\min}(1)^2`$ and use the terminal speed bound to choose that interval. Difference quotients of the position approximation give the corresponding terminal velocities. This completes the proof. $`\square`$
