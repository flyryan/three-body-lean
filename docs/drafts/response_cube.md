# Independent changes to 22 inputs

[Subject index](README.md#the-seven-pass-experiment-and-its-methods) · [Reader’s guide](../Seven.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

The [public coefficient file and arithmetic checks](../Seven.md#reproducing-the-coefficient-checks) test the numbers used in the proof. Bounds on the physical trajectories are separate.

Use the benchmark positions and velocities, masses $`(3,4,5)`$ and $`G=1`$ as a center $`\beta_0`$. Vary **all 22 numbers independently**. Index the nine position components in body order, then the nine velocities, the three masses and $`G`$. Write $`x=\beta-\beta_0`$ and $`r=\|x\|_\infty`$.

**Response theorem.** For $`r\le 2^{-16}`$ the seven qualifying events of the preflight theorem have the same labels in chronological order. Each of the fourteen scalar measurements $`f`$, a time or a distance, extends holomorphically in the complex input displacement on a neighborhood of this closed polydisk. For each there is an explicit polynomial

```math
             p(x)=c+\sum_i l_i x_i+\sum_{i\le j} q_{ij}x_ix_j
                                                                    \tag{RC1}
```

in original units. The [coefficient table](../data/response_cube.json) contains enclosures of all constant, linear and quadratic Taylor coefficients at zero, plus bounds for cubic and higher terms. A distance always means the minimum itself, with no squaring. The complex extension uses the polynomial readout for this distance.

Write $`T_2 f`$ for the true Taylor polynomial. The errors $`e_0,e_1,e_2`$ bound the absolute coefficient sums of the three homogeneous parts of $`T_2 f-p`$. The table entries for each complex radius $`R_j=2^{-j}`$ give

```math
              |f(x)-T_2 f(x)|\le K_j r^3,\qquad r\le R_j .          \tag{RC2}
```

All table integers other than indices and metadata use a common denominator $`2^{224}`$. For a point input the absolute error from (RC1) is at most $`e_0+e_1r+e_2r^2+\min_{j:r\le R_j}K_j r^3`$. The table includes separate bounds on the **total** real error for the larger radii. Take the smaller applicable upper bound. For interval inputs within the domain, bound the polynomial separately by expanding at the query center. Use the largest possible $`r`$ in the error bound.

The evaluator (`response_cube.py`) needs only the table. Form the 253 quadratic monomials once and take 14 dot products of length 275. Rational points are handled by clearing a common denominator. No integration or training examples are used in a query. The work to **derive** the table is substantial and uses the dynamics.

## Transport of a parameter polynomial

Use simultaneous time $`s`$, the 29 coordinates $`Y`$ and the ten frozen coefficients as in the signed variation method. On each reference cell of width $`w`$ let $`P`$ be a polynomial of degree $`n`$ with coordinate bounds $`b`$ on $`|Y-P|`$. Here $`Y`$ is the exact nominal solution. For perturbed solution $`X`$ and normalized parameters $`\theta`$ in the closed unit polydisk, use a polynomial $`\Delta(z,\theta)`$ with degrees 1 and 2 only in $`\theta`$, degree at most $`n`$ in cell fraction $`z`$. The values at the left end of a cell after the first are obtained by **exact summation** at the preceding right end. Our step test bounds $`e=X-Y-\Delta`$.

At a graph node $`i`$ let $`p_i`$ bound the modulus of its evaluation on $`P`$ and $`d_i`$ that of its change from $`P`$ to $`P+\Delta`$. For the moment assume we also know

```math
   |\Delta'-w(\Phi(P+\Delta)-\Phi(P))|\le R_\Delta .
```

At an input use trial bounds $`e_i`$ on the modulus of $`e`$ and put $`n_i=0`$. At each node propagate bounds $`e_i`$ on the change from $`Y`$ to $`X`$ minus the change from $`P`$ to $`P+\Delta`$, and $`n_i`$ for this same difference after further subtracting the node differential at $`P`$ applied to $`e`$. Propagate $`b_i`$ as for (SV1). A product has

```math
 \begin{aligned}
 L_{ij}&=b_i(d_j+e_j)+b_j(d_i+e_i)+d_i e_j+d_j e_i+e_i e_j,\\ e_{ij}&=p_i e_j+p_j e_i+L_{ij},\qquad
 n_{ij}=p_i n_j+p_j n_i+L_{ij}.
 \end{aligned}
```

These formulas bound all terms of the exact product difference, including mixed terms. Thus (SV1) with incoming error for $`e`$ and forcing $`R_\Delta`$ gives the required test. Signed products transport the errors, and $`d_i+e_i`$ bounds the displacement at state inputs. The real reference plus its displacement gives a full enclosure for event isolation. The same proof works on complex input disks with **real** cell fraction. The polynomial vector field and analytic lift, with the strict tube estimates, give holomorphic dependence there.

Here is the residual computation in the [integer implementation](../../checks/src/quadratic_transport.hpp). At each node store the rounded time polynomial $`\widehat p`$ at the reference, with coefficient-sum error $`a`$ from the ordinary polynomial verifier. Store also the signed change polynomial $`\widehat d`$ at degrees one and two, with error $`u`$. Write $`P_i^*,D_i^*`$ for the coefficient norms of the two stored polynomials after parameter scaling. At a product use

```math
 u_{ij}\le C_{ij}
 +(P_i^*+a_i+D_i^*)u_j+(P_j^*+a_j+D_j^*)u_i+u_i u_j
 +a_iD_j^*+a_jD_i^* .                                              \tag{RC3}
```

The right side is the new error bound. The term $`C_{ij}`$ covers truncation and rounding in the product of the stored polynomials. For degrees one and two, sum products of absolute coefficients with time indices adding to more than $`n`$, and one rounding unit for each retained coefficient. For degrees three and four include the full product norms of the contributing homogeneous parts. The implementation keeps these charges by parameter degree $`k`$ and rounds them up after multiplying by $`2^{-k(j-14)}`$ for target radius $`2^{-j}`$. Additions sum errors. Scaling uses the absolute constant times the input error plus the uncertainty of the constant times the retained change norm and the rounding charge. Therefore $`d_i=D_i^*+u_i`$ is sufficient.

The recurrence uses the stored change in the field to form the next coefficient by integration with one truncation per entry. Thus $`R_\Delta`$ can use $`|w|`$ times the output error and the magnitude bound of the retained time coefficient of degree $`n`$, plus $`\sum_{i=1}^n i`$ rounding units for each integrated parameter column, scaled according to its degree. The construction at the first left end charges the entire difference between the true lifted initial displacement and the stored columns. Shifted readouts also include the discarded fractional bits. This establishes all the bounds used by the step test.

## A separate certificate for derivatives

The scalar operations (`quadratic_transport.py`) use a polynomial and a norm error. Addition, multiplication and rounding are bounded by coefficient sums. An inverse proposal $`b`$ is certified by $`\|1-xb\|/(|x_0|-d)`$ when $`\|x-x_0\|\le d<|x_0|`$. A square root proposal $`a`$ about $`x_0>d`$ is certified by

```math
     \frac{\|x-a^2\|}{\sqrt{x_0-d}+a_0-\|a-a_0\|},
     \qquad a_0>\|a-a_0\|.
```

For values on the complex disk the positive square root branch has real part at least $`\sqrt{x_0-d}`$.

Independently run the calculation in the algebra of Taylor polynomials truncated above total parameter degree two, with coefficient-sum norm. This norm is submultiplicative. The same bounds work, since all terms of degree three and higher vanish **in this algebra**. In the square root test use the binomial expansion

```math
 \|\sqrt x-\sqrt{x_0}\|\le\sqrt{x_0}-\sqrt{x_0-d}
```

and bound the inverse of the sum by the geometric series. The lift uses a fixed Hopf chart and separated real choices for the signs and maxima, so these power series have the required constant term. The truncated calculation solves precisely the differential equations of the first two Taylor degrees. Its error is a sum of errors of **coefficients**. It is never used on its own as a bound on values away from the center.

At a nominal critical point $`s_*`$ let $`g`$ be the radial polynomial, $`k=t_s`$ and $`D=2a^2 d_i`$ so that the physical distance $`f_d`$ satisfies $`(f_d)_s=Dg`$. Evaluate functions at $`s_*`$, letting their inputs vary. Use $`L=g_s`$, a prime for another $`s`$ derivative, and a subscript 0 for the unperturbed input. The branch of event times has displacement $`h=s_{\rm event}-s_*`$. Put $`b=-g/L`$. In the truncated algebra $`g`$ has zero constant, $`L_0>0`$, and

```math
 \begin{aligned}
 h&=b-\frac{g''_0 b^2}{2L_0},\\ f_t^{\rm event}&=t+k h+\frac12 k'_0 b^2,\\ f_d^{\rm event}&=f_d-\frac12 D_0 L_0 b^2 .
 \end{aligned}                                                     \tag{RC4}
```

The last identity follows by integrating $`Dg`$ to a root. The derivative calculation (`encounter_derivatives.py`) evaluates (RC4), charging all interval and algebra errors. The nominal event is isolated beforehand and the snapshot at $`s_*`$ uses only real cell fractions in a certified bracket. After converting the linear and quadratic terms to physical units we charge every coefficient rounding. A separate tighter interval for the nominal event gives the constant and its error.

## Complex time and a cubic bound

For a finite complex change of input, enclose the state at the same **real** section $`s_*`$. To extend to complex time, choose $`H>0`$ and boxes of complex disks containing this state with additional radii strictly larger than $`H`$ times the componentwise supremum of the field there. Continuation along each complex radius and analytic uniqueness give a single solution on $`|h|\le H`$. Verify

```math
       |g(s_*)|+ H\sup|g'-L_0|< H L_0.
```

Rouché's theorem gives one simple root for each input. Its analytic dependence follows by local inversion and uniqueness. For real inputs the root is real by conjugation, is a minimum by the slope test, and is in the reference cell. Bounds on the changes of physical time and distance verify the horizon, cutoff and ordering. The separate count over all cells excludes extra events.

For completeness the following estimates turn (RC4) into a bound on the full complex outputs. Use a positive lower bound $`\ell`$ for $`|L|`$, upper bound $`B`$ for $`|b|`$, and suprema throughout the complex continuation disk. Put

```math
 J=\sup|g''|\,H^2(H+B)/(2\ell),\qquad
 E=\frac{\sup|g''-g''_0|H^2+|g''_0|(J+B^2\sup|g'-L_0|/L_0)}{2\ell}.
```

The integral remainder for $`g`$ gives $`|h-b|\le\sup|g''|H^2/(2\ell)`$. Hence $`|h^2-b^2|\le J`$ and $`|h-b+g''_0 b^2/(2L_0)|\le E`$. The time and distance errors in (RC4) are bounded respectively by

```math
 \begin{aligned}
 &\sup|k|E+\tfrac12(\sup|k'-k'_0|H^2+|k'_0|J),\\ &\tfrac12\big(\sup_{u,v}|D(u)g'(v)-D_0L_0|H^2+|D_0L_0|J\big).
 \end{aligned}
```

For the second line integrate $`-D(u)\int_u^h g'(v)\,dv`$ along the segment from $`0`$ to $`h`$, using displacements from $`s_*`$. This identity holds also for the complex continuation by analyticity.

At each radius $`R_j`$ these bounds and ordinary polynomial arithmetic give a certificate on the full complex polydisk. Add the coefficient-sum difference from (RC1) on that disk and $`e_0+e_1R_j+e_2R_j^2`$. The resulting number bounds $`|f-T_2 f|`$. Divide by $`R_j^3`$ and round up to obtain $`K_j`$. On each complex line through zero the quotient of this residual by the cube of the line parameter is holomorphic, so the maximum principle proves (RC2), including at $`r=0`$.

The additional real check proposes a critical-point polynomial in cell fraction by two corrections using a fixed nominal slope. It encloses the full radial residual there by $`E_g`$ and verifies a positive lower slope $`m`$ on the interval to the true root. The time discrepancy is at most $`\sup|k| E_g/m`$, the distance discrepancy at most $`\sup|D| E_g^2/m`$ by monotonicity. Only the final residual matters.

## Reproduction

The verification (`verify_response_cube.py`) starts from the physical center and computes 144 reference cells, width $`1/2`$, degree 108 at 416 bits, with four Jacobian pieces. The transport uses degree 34 in cell time and 220 bits, with 22 linear and 253 quadratic columns. Reference cells for readout are found by the search. The complex radii use $`j=16,17,18,20,22,24,28`$. The additional real checks use $`j=16,17,18`$. No list of encounters is read to construct the table.

The derivative tests apply translations, boosts, rotations, Newtonian similarity, reciprocal changes of mass and $`G`$, and simultaneous rescaling of speed and gravity. There are 336 scalar equalities through the second degree. Three point tests use a separately integrated grid at 448 bits. Five velocities on the one-parameter family supply 70 comparisons with the independently computed degree-twelve polynomials. These tests are diagnostics in addition to the uniform proof.
