# Reconstructing escape data

[Subject index](README.md#reading-the-motion-from-its-size) · [Reader’s guide](../SizeRecords.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

This section implements [escape rigidity](hyperbolic_inertia.md) for a rational class of scattering parameters. The inverse (`hyperbolic_trace.py`) receives $`G`$, three scalar coefficients $`K,H_0,L_0`$, and the four potential rows in (HI3) through degree 80. It returns the masses and a Gram matrix of the two relative limiting velocities and two relative position offsets. It receives no labels, signature roots, initial motion or approximations to the answer. The tail evaluator (`hyperbolic_tail.py`) constructs certified Cartesian positions and velocities at sufficiently large finite times.

The implementation uses rational $`G`$, masses, limiting pair speeds and relative Gram entries. A square root in lifting this Gram matrix to Cartesian coordinates need not be rational. All physical rank and scalar comparisons in the inverse use exact arithmetic. Outside the indicated chart, a failed test carries no uniqueness implication.

## Identifying the unknown quadratic factors

Suppose a leading row $`u=U_0`$ is the sum of $`m\le3`$ distinct terms in (HI4). Form the Wronskian with the $`m`$ terms as its first $`m`$ columns and $`u`$ as the last. Factoring $`Q_i^{-m-1/2}`$ from the first columns gives an annihilating differential equation

```math
           \sum_{j=0}^m A_j(z)\,u^{(j)}(z)=0,\qquad
           \deg A_j\le (3m^2-m)/2+j .                             \tag{HC1}
```

The leading coefficient is nonzero by independence. The degree bound follows by adding $`2m-k`$ for all rows $`0\le k\le m`$ except row $`j`$.

Search the rational kernel of the coefficient equations for (HC1) for $`m=1,2,3`$. A modular inverse and lifting of the residual give a candidate. All rows are then checked over the integers, and ordinary exact elimination is a fallback. Every nonzero accepted relation is exact on a realizable trace. Indeed its residual is a sum of at most three terms with numerators of degree at most 18 over $`Q_i^{7/2}`$. By (HI12), a nonzero residual has order at most $`54+9+2=65`$. The test includes degrees 0 through at least 77.

At an ordinary point of a linear differential equation a solution is analytic. Thus every nonconstant signature root is a zero of the highest nonzero coefficient in the relation. Factor this polynomial over the rationals. A real rational root supplies a candidate square and a nonreal irreducible quadratic supplies a candidate after normalization at zero. Include the constant one. Only these types are needed in the indicated chart. Weights are found linearly, dropping any zero weights from apparent singularities. At most three positive groups remain. They are checked on the entire input row.

For the rational class the implementation first solves a single system for all the rational candidates. If the system is underdetermined, it tests subsets of at most three terms. The subset comparison needs only (HI12) for at most six terms. For integer kernels, all modular lifting choices affect the time to obtain a relation, without any role in its correctness.

## A rational alternative to choosing eigenvectors

Once the terms $`p_i,Q_i=1+2x_i z+y_i z^2`$ have been identified, put

```math
  Z_i=\frac{m_jm_k}{M}R_i^2 .
```

Read these inertia weights by matching

```math
                    \sum_i Z_i Q_i=K+2H_0 z+L_0 z^2 .             \tag{HC2}
```

Independent quadratics require just a three-by-three solve. With dependence, $`c=0`$ in (HI5), by independence of the three line forms if $`c\ne0`$. In these axes the off-diagonal element of $`u_i u_i^\top`$ has square

```math
                     \frac{y_i-x_i^2}{K L_0-H_0^2}.
```

This follows by writing the two terms of $`Q_i`$ as weighted squares of $`l_1,l_2`$ with weights summing to one. Both $`H`$ and the identity are diagonal. Consequently the three signed numbers $`r_i=\pm p_i\sqrt{y_i-x_i^2}`$ have sum zero, and

```math
                         \sum_i Z_i r_i/p_i=0 .                    \tag{HC3}
```

For three distinct terms, multiply this last equation by one nonzero $`r_j`$ and use $`2r_i r_j=r_k^2-r_i^2-r_j^2`$ to obtain an additional rational equation. The system has full rank because the three line forms are independent.

For two terms the smaller value of $`p_g^2(y_g-x_g^2)`$ marks the singleton $`s`$. Write $`p`$ for the other group. Recover the combined $`Z_s,Z_p`$ by (HC2) and put $`a=\sqrt{(y_s-x_s^2)/(y_p-x_p^2)}`$. The two individual potential weights and inertia weights within $`p`$ are, after choosing the order,

```math
                p_\pm=(p_p\pm a p_s)/2,\qquad
                Z_\pm=(Z_p\pm a Z_s)/2 .
```

Indeed this is the cancellation of the off-diagonal entries in (HC3) and in $`H`$. The square root is rational under the stated assumptions, since it is the ratio of the difference in individual weights to the positive singleton weight.

Now $`p_i^2 Z_i/G^2=(m_jm_k)^3/M`$. Cube roots of ratios give the mass fractions and a positive fifth root gives $`M`$. Then $`R_i=Gm_jm_k/p_i`$. The three speeds determine the upper two-by-two block of the relative Gram matrix.

## Solving for the other Gram entries

In the formal four-vector basis of the two limiting relative velocities and the two relative offsets, form (HI3) without extracting Cartesian coordinates. The linear coefficients in the velocity-offset block are obtained by evaluating the recurrence at zero and at unit coordinates. This works also at indefinite trial matrices, since their leading velocity block is unchanged. In the collinear case impose the known linear relation between the two velocities. The first potential row after $`U_0`$ gives the mixed block except for the reflection case in (HI8).

For that case take half-sum and half-difference coordinates on the two edges of equal speed. They have even and odd parity under the label symmetry. The diagonal mixed entries are known. To determine the off-diagonal entries subtract a trial with those entries zero and solve for a constant times $`Q_s^{-3/2}`$ plus a quadratic divided by $`Q_p^{5/2}`$. The numerator modulo $`Q_p`$ gives the square of the affine function from the two missing mixed entries, as in the proof following (HI8). Concretely in these body coordinates the difference term is $`3p_+ P^2/R_+^4`$ in the numerator modulo $`Q_p`$, with

```math
 P=(1+\lambda_{\rm even} z)\, A_{\rm even}\cdot C_{\rm odd}
   +(1+\lambda_{\rm odd} z)\, A_{\rm odd}\cdot C_{\rm even}.
```

The odd eigenvalue is $`x_s`$, and the mean of the two eigenvalues weighted by squared column lengths is $`x_p`$ in this formula. Take one square root in the imaginary quadratic extension. If $`w`$ is the value of $`P^2`$, its square root has squared real part $`(\sqrt{w\bar w}+\mathrm{Re}\,w)/2`$. This recovers the rational affine coefficients up to common sign. The purely imaginary case uses the squared imaginary part directly.

With the mixed block fixed, the two rows $`U_2,U_3`$ are affine in the last symmetric block. Each appearance of that block uses at least two powers of $`y`$. The proof of (HI9)–(HI11) gives injectivity of this linear system even on symmetric differences, apart from the symmetric case with both missing mixed entries zero. In that case use the two diagonal equations in the parity frame and the rank-one condition for the normal components. Choose either sign of their mutual product. The implementation tries low degrees first, then the full cutoff if the rank is insufficient. Finally it checks positive semidefiniteness, rank at most three and equality of **all** the input coefficients on recomputing them from the answer.

## From the recovered data to an actual orbit

The following explicit convergence bound also proves existence of a physical hyperbolic motion for every example. Work in body coordinates, setting $`A_0=C_0=0`$ by a choice of frame. Let $`d`$ be the smallest limiting pair speed and $`C_*`$ any upper bound on the largest $`|C_i|`$. Define

```math
        r=d/8,\qquad s=\min\left(\frac{d^3}{256GM},
                          \frac{d}{16(C_*+4GM/d^2)}\right).
```

Use the norm on vector power series that sums the Euclidean norms of the coefficients weighted by $`s^j(4s)^k`$ at power $`y^j z^k`$, then takes a maximum over bodies. For a scalar series use absolute values. Products and scalar products have the usual convolution bounds. We solve for $`Y=A+V`$ with

```math
 V=y C+z B+
   \mathcal L^{-1}_{\ge2}\left(y[F(A+V)-F(A)]\right),\qquad
 \mathcal L=\mathcal D(\mathcal D-1),\quad B=-F(A).                \tag{HC4}
```

On total degree $`n\ge2`$, $`\mathcal D=n-y\partial_z`$ and the subtracted operator has norm at most $`n/4`$. Thus both factors can be inverted there with product norm at most
$`1/[(3n/4)(3n/4-1)]\le4/3`$. The degree-one term solves its own equation since $`\mathcal L(zB)=-yB`$.

In the closed ball of zero-constant series of norm at most $`r`$, each relative displacement changes by at most $`d/4`$. Its squared length changes by at most $`9/16`$ in units of its leading square. The binomial series for inverse powers converge absolutely. A bound on the derivative of the force in this ball, including the factor two for relative displacement, is

```math
 \frac{2GM}{d^3}\left[(16/7)^{3/2}
           +3(5/4)^2(16/7)^{5/2}\right]<\frac{96GM}{d^3}.
```

It follows that (HC4) has Lipschitz constant at most $`1/2`$. Since $`|B_i|\le GM/d^2`$, its constant part in the iteration has norm at most $`r/2`$. There is a unique fixed point in the ball. Substitution at $`y=1/t,z=\log(t)/t`$ in its region of convergence gives a classical solution on a late tail with the prescribed asymptotic parameters. The force uses all three bodies, and each pair remains separated there.

For $`t\ge3`$ with $`\eta=\max(1/(ts),\log(t)/(4ts))\le1/2`$, the position and velocity errors on truncating at total degree $`n\ge2`$ are at most

```math
       t r\eta^{n+1},\qquad
       r\left(1+\frac54(n+1)\right)\eta^{n+1},                     \tag{HC5}
```

respectively, per body. Indeed the velocity series is $`(1-\mathcal D)Y`$ and the corresponding weighted factor $`(1+5j/4)\eta^j`$ decreases for $`j\ge n+1`$. Both ratios decrease on this range, giving a connected interval all the way to infinity.

The separate evaluation code orders the series as $`Y=\sum t^{-j}P_j(\log t)`$. It computes the coefficients of the three distances by squaring, then cubes the resulting roots and takes series reciprocals. The next polynomial $`P_j`$ solves

```math
        P_j''-(2j-1)P_j'+j(j-1)P_j=[t^{1-j}]F(Y)
```

where primes denote differentiation in $`\log t`$. Solve from high powers down at $`j\ge2`$. Orthogonalization of the recovered Gram basis uses only rational operations before the final square-root lift. Both that lift and $`\log t`$ have directed enclosures. This procedure yields finite-time position and velocity boxes, which can then be used with an ordinary or regularized initial-value method.

## Exact tests and a pair requiring the fourth row

The verification (`verify_hyperbolic_trace.py`) supplies eleven choices of rational scattering parameters, including planar and spatial motions, collinear limiting velocities, a constant normalized square, linearly dependent but distinct quadratics, an isosceles velocity triangle with unequal outer masses, and coincident quadratics both with and without symmetry. Every inverse receives only the four rows and the three scalar coefficients together with $`G`$. All resulting mass triples and four-vector Gram matrices match the source up to one relabeling.

In one test take $`G=1`$ and

```math
 (m_0,m_1,m_2)=\left(\frac{415233}{1178},\frac{17576}{1185},
                         \frac{36504}{3311}\right),
 \quad A_1=(5,12,0),\quad A_2=(9,12,0),
```

```math
                 C_1=(1,-2,4),\qquad C_2=(5,6,-7).
```

The omitted vectors at vertex zero vanish. The three relative speeds are $`13,15,4`$ but the first two signatures coincide. The test separates them using (HC2)–(HC3). At $`t=2^{20}`$ the degree-twelve position tail is below $`6.5\,10^{-25}`$.

The fourth row can be essential. Use masses $`(3,2,2)`$, $`G=1`$ and

```math
  A_1=(3,4,0),\quad A_2=(-3,4,0),\qquad
  C_1=(2,-1,4),\quad C_2=(6,5,-7).
```

In the second motion exchange **only** the two last coordinates of the offsets, so $`C_1=(2,-1,-7)`$ and $`C_2=(6,5,4)`$. These are inequivalent, as a check of the labeled Gram matrices shows. The projected offsets agree and the sums in (HI7) agree groupwise. Hence $`U_0,U_1,U_2`$ agree to all orders. The affine function in (HI8)–(HI11) has zero constant term in the difference test, but nonzero slope. Directly the two values of $`U_3(0)`$ coincide and the coefficient of $`z`$ in the difference of $`U_3`$ is $`-12012/390625`$.

For ten of the recovered motions the second series calculation forms inertia from squared lengths and differentiates twice. All 420 compared potential coefficients agree exactly. Independently evaluate (HC5) at $`2^{20}`$ and $`2^{20}+1024`$. A degree-17 interval Cartesian step at 416 fractional bits from the first box overlaps the second box on all 180 compared coordinates, with each step output width below $`10^{-18}`$. The step is a consistency check. Convergence and the error bound come from (HC4)–(HC5). Controls include a change of $`10^{-50}`$ in the last coefficient, an inconsistent moment, a central limiting configuration and attempts to evaluate outside the tail.
