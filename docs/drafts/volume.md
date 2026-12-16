# Integrating over uncertain inputs

[Subject index](README.md#uncertainty-and-probability) · [Reader’s guide](../Uncertainty.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

<details>
<summary>Definitions and results used below</summary>

* [BV · Searching a whole range of initial states](uniform_prediction.md)
* [BW · A forecast for a region of starting data](family_positions.md)

</details>

An optimization over a set of initial states asks for an extreme value. A probability calculation requires an integral. We give the arithmetic argument separately. It applies both to the ordinary real variables of Theorem BV and to the extra cycle number in Theorem BW. A cube can contain inputs whose final cycle numbers differ by exponentially much.

**Proposed theorem CG.** Fix the number of real coordinates. Use rational polynomial sign tests with Boolean operations. Include coefficient bit lengths and degrees in input size $`L`$. A first-order description with a fixed total number of variables is allowed.

1. The volume of such a set in a given rational box can be computed to absolute error $`2^{-n}`$ in deterministic bit time polynomial in $`L+n`$.
2. One can also sum these volumes over **one** additional integer coordinate in a given finite range. The same bound holds, charging only the bit lengths of its limits. This is the sum with multiplicities. A point of the real base occurring over two integers contributes twice.
3. The box restriction in either assertion may be removed. Finiteness of volume is decidable in polynomial time, and in the finite case the same absolute approximation bound holds. The integer range must still be bounded.
4. Consequently the statements extend to the integrals of absolutely integrable functions with rational semialgebraic graphs, including the test for absolute integrability. For nonnegative integrands one can detect a zero integral and otherwise obtain relative precision in polynomial time.

Here a rational semialgebraic graph can specify nonrational **values**, for example a positive root. Dimension is fixed throughout. The theorem gives no efficient comparison of two integrals for exact equality. It is useful even for continuous probability models without a discrete coordinate.

The precision complexity for a fixed compact set is studied by [Lairez, Mezzarobba and Safey El Din](https://arxiv.org/pdf/1904.11705#page=1) via Picard–Fuchs equations. They discuss dependence on the input polynomials [on the last page](https://arxiv.org/pdf/1904.11705#page=8). Here both the polynomials and accuracy vary. The method below uses algebraic cells and interpolation. For broader background see [Binyamini and Novikov on complex cellular structures](https://annals.math.princeton.edu/2019/190-1/p03). We prove the particular analytic bounds we need. No claim of mathematical priority is intended.

## Two elementary controls on the complex extension

We use fixed-dimensional real quantifier elimination in the bit model, as in BV, and polynomial-time algebraic root operations in fixed dimension. See [Renegar, Part III](https://www.sciencedirect.com/science/article/pii/S0747717110800057) and the [fixed-variable statement and real algebraic conventions of Almagor, Ouaknine and Worrell](https://shaull.github.io/pub/AOW17.pdf#page=4). We use also the following bound from [Milnor, Theorem 2](https://www.math.uchicago.edu/~shmuel/QuantCourse%20/Milnor%2C%20betti%20numbers%20of%20real%20varieties.pdf#page=1). Common zeros of polynomials of degrees at most $`d\ge1`$ in $`m`$ real variables have at most $`d(2d-1)^{m-1}`$ connected components. Only isolated points will matter in the first application.

Suppose $`f`$ is holomorphic, nonvanishing on an open disk of radius $`r`$, and either constant or takes any value at most $`D`$ times. Then at its center

```math
                    |f'/f|\le 32\pi D/r .                       \tag{CG1}
```

To see this, normalize to the unit disk and let $`g`$ be a logarithm. First work with a slightly smaller closed disk rescaled to unit size. Choose $`a`$ maximizing $`(1-|a|)|g'(a)|=B`$. Assume $`B>0`$. On the disk of radius $`h=(1-|a|)/2`$ about $`a`$ one has $`|g'|\le2|g'(a)|`$. On the disk of radius $`h/8`$, the change of $`g'`$ from the center is at most $`(2/7)|g'(a)|`$ by Cauchy's estimates. Comparing with the linear term on that circle shows that $`g`$ covers the disk of radius $`B/32`$ about $`g(a)`$, by Rouché's theorem. A disk of radius greater than $`\pi D`$ would contain $`D+1`$ points differing by multiples of $`2\pi i`$. Exponentiation contradicts the hypothesis. Let the smaller disk tend to the given disk.

We will apply this to differences of two distinct roots over previously chosen base coordinates. On the complex neighborhoods used below all these roots are simple. At each level, at most two roots are used as ends, and the actual coordinate is an affine interpolation between them. The defining polynomials of the roots use only the preceding coordinates and one new variable. Their degrees are polynomial in $`L`$. Freeze all but one of the interpolation parameters at arbitrary complex constants. A nonconstant difference along the remaining variable has valence bounded by an explicit polynomial in $`L`$. Indeed include the defining equations down the tower, the interpolation equations, and the equation setting the difference to a specified complex value. At any point of the chosen branch the simple root equations solve successively for all auxiliary variables. A preimage of the value is isolated on this branch and hence in the **whole system**. Apply the real bound just given to its real and imaginary parts. There are only a fixed number of variables, even if the list of candidate roots has many entries. No bit-size condition on the frozen complex constants enters the bound.

Let $`d`$ now denote the fixed number of coordinates, including the discrete one if present. Take a common valence bound $`D\ge1`$ for every such construction. On shrinking each centered polydisk by the factor

```math
                   \sigma=1/(10^6 (d+1)D),
```

any one of the nonzero differences changes from its value at the center by less than $`1/100`$ times the modulus of that value. Integrate (CG1) along one coordinate at a time using at least half the original disk radius and exponentiate. Identically zero differences stay zero.

## Cutting at real parts, including complex roots

First scale all continuous coordinates into $`[0,1]`$, and remove quantifiers. It suffices to calculate the volume there. The exact scale factor costs $`O(L)`$ additional places. For a range of integers, translate it to $`0,\ldots,Q`$ and take the first real coordinate to be $`j/Q`$ if $`Q>0`$, treating it as real until summing. Substitute directly for a singleton.

Construct projection polynomials successively, from the last coordinate down to the first. At a particular level multiply the polynomials of positive degree in that coordinate into a single polynomial $`P(x,z)`$, including $`z(z-1)`$, where $`x`$ denotes the earlier coordinates. Keep all earlier-only tests for projection. Include leading coefficients of the positive-degree factors. Form an auxiliary polynomial $`B(x,z)`$ with roots, generically, all the distinct half sums of roots of $`P`$, allowing the two roots to agree. Take the square-free part in $`z`$ of

```math
               \mathop{\mathrm{Res}}\nolimits_u(P(x,u),P(x,2z-u))
```

over the rational function field in $`x`$, and clear denominators. Project its leading coefficient, its nonzero discriminant, and the denominators needed to guarantee the same root set after specialization. For example retain those in the two divisibilities of the resultant by $`B`$ and of a sufficiently high power of $`B`$ by the resultant. Discard zero polynomials, recording any constant truth values separately. By determinant formulas for resultants and subresultants, degrees and bit lengths at this step are polynomial in the preceding ones. To spell out the size point, gcd and square-free division can be done using the first nonzero subresultant and ordinary exact univariate division after clearing powers of the leading coefficient. A determinant of polynomial order multiplies degrees by at most that order and adds at most polynomially many bits per coefficient by the product expansion. The number of variables and the number of successive levels are fixed. Thus the complete lists have polynomial size and cost. On the complement of the projected zeros the roots of $`B`$ are simple and include all roots of $`P`$.

Form open cells upwards on the real cube. At each level use consecutive **real** roots $`\alpha<\beta`$ of $`B`$ between and including 0 and 1. Put

```math
                z=\alpha(x)+u(\beta(x)-\alpha(x)),\qquad 0 < u<1 .
                                                                   \tag{CG2}
```

All roots continue locally without collision over the base cell. The indexed real roots are global functions there. There are polynomially many cells since each of a fixed number of stages branches at most by the corresponding degree. All original signs are fixed on each open cell. Missing seams have volume zero, by integrating over consecutive coordinates. In the integer case this assertion is used only **after** the first level, where seams and some short intervals are handled individually below. The extra roots may subdivide a sign interval harmlessly.

For each real parameter tuple $`u`$ in a cell, the triangular map (CG2) and its Jacobian factors extend holomorphically to a polydisk of radii at least

```math
                   \lambda\min(u_i,1-u_i),\qquad
                   \lambda=(\sigma/8)^{d+1}.                     \tag{CG3}
```

Every factor $`\beta-\alpha`$ has absolute value at most 2 there. Here are details, since real-root separation alone does not imply this assertion. Inductively all the required projected polynomials are nonzero on the preceding polydisk. There the new $`B`$ has nonzero leading coefficient and simple roots. Over a polydisk these roots continue as single-valued holomorphic functions, by ordinary root continuation and simple connectivity. A root of $`P`$ at any point is among them. Its local portion in the simple list is fixed, even for a multiple root of $`P`$, by continuity of the roots counted with multiplicities. Thus the subset coming from $`P`$ is unchanged on this polydisk.

At the real center the real part of any root $`\gamma`$ of $`P`$ is itself a real root of $`B`$, by conjugation. It lies outside $`(\alpha,\beta)`$. If it is on the left, the two vectors $`\alpha-\gamma`$ and $`u(\beta-\alpha)`$ have nonnegative real inner product. Their sum therefore has modulus at least the larger of their moduli. On the $`\sigma`$ shrink of the old polydisk each nonzero difference changes by less than a hundredth relatively. Moving $`u`$ as well by at most $`\min(u,1-u)/8`$ changes the sum by less than half of that larger modulus. Thus (CG2) avoids $`\gamma`$ throughout. On the right use $`\beta-\gamma`$ and $`-(1-u)(\beta-\alpha)`$. This proves the next nonvanishing condition and bounds the new width by twice its real modulus. The first level uses constant roots. Iteration proves (CG3). It is only the original $`P`$ at a level, including the projected conditions from above, which must avoid zero on complex arguments. Avoidance of **every** auxiliary half sum there would require a different argument.

## Quadrature with an integer coordinate

On cells whose signs pass, integrate the product of continuous widths. It is the Jacobian since (CG2) is triangular. For a section at a specified first coordinate omit the first width. The product has analytic bound $`2^d`$ in (CG3), and is at most one on the real cell. Let $`N_0`$ bound the number of cells. Truncate each continuous parameter to $`[2^{-b},1-2^{-b}]`$. The total missed measure is at most

```math
                  2d N_0(Q+1)2^{-b}
```

using $`Q=0`$ in the all-real problem. Take $`b`$ polynomially large for the desired error, including scale factors. In the discrete case handle any integer exactly on a first-level seam separately by the all-real algorithm for that slice. Also handle the two deleted end strips in **each first-coordinate interval** separately this way. Once $`2^{-b}Q<1/2`$ each such strip contains at most one grid point. Algebraic comparisons and bisection find them. The remaining first-coordinate grid points are retained without loss.

In each remaining parameter use dyadic bands $`[2^{-i-1},2^{-i}]`$ and their reflections. Subdivide each band into $`\lceil 4R_*/\lambda\rceil`$ equal panels with $`R_*=2^{5d+4}`$. This has polynomial cost for fixed $`d`$. Shared discrete endpoints are assigned just once. On rescaling each product panel to $`[-1,1]^d`$ the integrand is holomorphic and bounded by $`2^d`$ on the complex polydisk of radius $`R_*`$. Interpolate on an equally spaced rational grid of degree $`m`$ per parameter. The one-dimensional interpolation norm is at most $`(2e)^m`$ for $`m\ge1`$, by bounding each numerator by $`2^m`$ and using the denominator $`(2/m)^m i!(m-i)!`$. The tensor norm is at most $`6^{dm}`$. Truncating the Taylor series in each variable costs at most $`C_d R_*^{-m}`$ on the real cube by Cauchy's estimates. Using this polynomial as comparison proves error at most

```math
                  (1+6^{dm}) C_d R_*^{-m}.
```

Take $`m=O_d(1+b+n+\log(N_0+1)+L)`$ with the constant chosen large enough, and use an additional $`O_d(m)`$ bits of precision at each node to cover interpolation amplification. The tail and interpolation weights can be charged, for example, by summing these bounds over the $`N_0`$ original cells and the $`Q+1`$ possible slices, since each original cell has unit parameter volume. One may further divide the error budget by the polynomial number of special slices and panels.

Use dyadic numerical values at the nodes. Integration of the resulting rational polynomials in the continuous coordinates is exact. The discrete parameter on a first-level panel is an affine function of $`j`$ with coefficients in the field of its two algebraic endpoints. Find the first and last admissible integer by exact comparisons. Sum powers of $`j`$ by the triangular identities from $`(j+1)^{i+1}-j^{i+1}`$. This computes the contribution of **all** its integers with polynomial bit work. Indeed powers through degree $`m`$ cost $`O(m(1+\log(Q+1)))`$ bits before the panel conversion. That conversion uses at most $`O(m)`$ powers of two algebraic endpoints of polynomial degree and height and the reciprocal of a nonzero difference. Evaluate the resulting polynomial-size rational expression with algebraic arguments by clearing the indicated powers of the denominator. Equivalently expand in the two endpoints and use real algebraic comparisons to round each panel sum separately. Exact coefficients here have polynomial bit size by binomial expansion. There is no need to form a number field containing endpoints from different panels.

For clarity, all root choices and membership samples at each node cost polynomial bit time. Only a fixed number of successively adjoined real roots occur in one evaluation. At a level the specialized polynomial has real algebraic coefficients in this tower. One may eliminate the preceding variables with their isolating inequalities to obtain one-variable tests for the roots. Isolate and order these roots by univariate polynomial algorithms and keep rational isolating intervals. Degrees, bit lengths and separation costs stay polynomial by fixed-dimensional elimination with a fixed number of stages. The width product and any rounding comparison involve just this tower. Thus it is the number of separate evaluations that grows with the precision and degrees, while the size of a single tower stays polynomial. This proves the bounded cases.

## Unbounded regions and integrable densities

We give an elementary cutoff argument to avoid a tail promise. For a set $`S\subset\mathbb R^l`$ in the input, with a fixed integer index temporarily substituted if present, put

```math
 S_R=S\cap\{R/2\le\|x\|_\infty\le R\},\qquad R\ge 2.
```

Let $`a(R)`$ be the supremum of $`\prod_{i=1}^l h_i`$ for lengths $`0<h_i\le2R`$ satisfying the following nested condition. One can choose an interval of length $`h_1`$ in the first variable so that at **each** of its points one can choose an interval of length $`h_2`$ in the second, and so on, with every final point in $`S_R`$. Intervals can be open. Put $`a=0`$ if no choices exist. Endpoints at all stages are required in $`[-R,R]`$. This is a fixed-variable formula, and

```math
           a(R)\le |S_R|\le C (1+\log R)^l a(R)+C/R,             \tag{CG4}
```

where $`C\ge1`$ can be bounded by a polynomial in the input size at fixed dimension.

Here is a proof. The lower bound is successive integration of the sections, without choosing a measurable family of intervals. For the other direction work from the last variable backwards. A line fiber of the current set has at most $`N`$ intervals and isolated points, with $`N`$ polynomial, by eliminating the already treated coordinates, keeping the interval lengths as free variables. A fiber of longest open interval length $`b`$ thus has measure at most $`Nb`$. Discard fibers with $`b<R^{-2l-2}`$, losing at most $`N(2R)^{l-1}R^{-2l-2}`$ at this step. For the others bound the fiber measure by

```math
       2N\sum_{h} h\,\mathbf1\{\text{there is an open interval of length }h\},
```

using dyadic lengths from the first power of two below $`R^{-2l-2}`$ through $`2R`$. The sets in the indicators are exactly the new bases for the nested condition. Repeat through the remaining coordinates. Every surviving product is at most $`a(R)`$. There are $`O_l((1+\log R)^l)`$ possible length tuples. At intermediate discards, sums of earlier weights are at most $`(8NR)^l`$, or $`(8NR)^{l-i}`$ with $`i`$ coordinates left. The total loss is at most $`C/R`$. This proves (CG4).

Finite volume forces $`a(R)\to0`$. This limit condition can be decided by real elimination, and it also suffices, with an effective bit cutoff. Indeed eliminate to obtain sign tests for the graph of $`a`$. The product of the nonzero test polynomials vanishes on it, since a graph has empty interior. Remove powers of $`1/R`$ after the change of variable $`z=1/R`$, giving an integer polynomial $`P(z,y)`$ with $`P(0,y)`$ nonzero as a polynomial. For small positive $`z`$, $`y=a(1/z)`$ tends to zero. If the lowest power with nonzero coefficient in $`P(0,y)`$ is $`y^m`$, then $`m\ge1`$ and

```math
      y^m/2\le |P(0,y)|=|P(0,y)-P(z,y)|\le C_1 z
```

when $`0\le y<1/(2C_1)`$, taking $`C_1>1`$ larger than the coefficient absolute sum. This last range holds beyond a radius of polynomial bit size, by one more elimination followed by an ordinary univariate root bound. All polynomial degrees and $`\log C_1`$ are polynomially bounded. Sum (CG4) over dyadic annuli. The sum beyond $`R=2^b`$ is less than $`2^{-n}`$ for $`b`$ polynomial in $`L+n`$, using the geometric decay $`2^{-b/m}`$ against a fixed power of $`b`$.

For indexed sets, test existence of a bad **real** index by eliminating all other variables in the failure of the limit condition, keeping the index free. Test the resulting one-dimensional set for **an integer** in range by root isolation, checking singletons too. The quantitative argument at an individual integer uses only polynomial degree and coefficient bounds, uniform after substitution of any such integer. A common sufficiently large cutoff is effective. For example at each fixed elimination stage one may use the polynomial size bound of the algorithm on the maximum input length at that stage. Alternatively try successive bit cutoffs with the uniform degree and coefficient bound in the small-$`y`$ test, eliminating to one index to verify the range for every admissible integer. Allow an extra $`\lceil\log_2(Q+1)\rceil`$ digits when budgeting the tail.

For nonnegative functions apply the volume result under their graphs. For signed functions use positive and negative parts. A positive volume in the ordinary case is witnessed by an open box, since the complement of the zero sets of the nonzero test polynomials has full measure. Its size can be bounded below by $`2^{-\mathrm{poly}(L)}`$ by eliminating in the open-box test and using a univariate root bound. With an integer coordinate, find an admissible integer possessing such a box by the same one-coordinate test as above. Thus relative approximation in the nonnegative case takes polynomial bit time as well. This finishes the proof. $`\square`$

## Cost of a small boundary ambiguity

We record a further bound for the use of these integrations. In a fixed bounded cube in $`d`$ dimensions, the volume within max distance $`\epsilon<1`$ of a union of $`s`$ nonzero polynomial zero sets of degrees at most $`l\ge1`$ is at most

```math
                           C_d s l^d\epsilon .                    \tag{CG5}
```

Here and below a fixed enlargement of the cube changes the constant. Scaling a cube of side $`L\ge1`$ costs at most an additional $`L^{d-1}`$. The exponent of $`\epsilon`$ is independent of degree.

Use a grid of $`N`$ intervals per axis with mesh comparable to $`\epsilon`$. A single zero set meets at most $`C_d l^d N^{d-1}`$ closed grid boxes. In one dimension use the root bound. In higher dimension inspect all axis grid hyperplanes. For each coordinate at most $`l`$ entire hyperplanes are zeros by polynomial division. On each other hyperplane use induction, counting also the boxes on the other side. A box hit only in its interior contains a whole connected component, since the boundary is missed. There are at most $`l(2l-1)^{d-1}`$ such boxes by the real component bound. Include neighboring boxes to cover the $`\epsilon`$ neighborhood. This also bounds the ambiguity near all lower-dimensional seams in a fixed-dimensional algebraic decomposition with polynomially many defining polynomials of polynomial degree.
