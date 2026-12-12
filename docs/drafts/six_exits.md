# Six possible directions after a near miss

[Subject index](README.md#periodic-motion-and-lineups) · [Reader’s guide](../PeriodicMotion.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

<details>
<summary>Definitions and results used below</summary>

* [BA · Repeating orbits at zero angular momentum](zero_momentum_words.md)

</details>

Three equal point masses begin at the vertices of a unit equilateral triangle. Give them velocities directly towards the center, equal in magnitude to their distances from the center. With $`G=1/6`$ all three reach the center at time $`2/3`$. What do nearby solutions suggest should happen next?

**Proposed theorem BB.** Keep the masses, **all starting positions**, zero energy, zero angular momentum and zero center velocity fixed. There are at least six families of changes of velocity, tending to zero, for which the solutions are ordinary for all future time and converge uniformly in position on every compact time interval. They have the same limiting motion through the triple collision. After it, their six limits are rectilinear Euler ejections on six different lines. Each label can be the middle body in two ways.

In each case the limiting line is obtained from the starting line of the two outer labels by one of the two signed turns $`\pm\theta`$, with

```math
                   57.380^\circ < \theta < 57.383^\circ .       \tag{BB1}
```

A rigid translation or rotation of the entire example is immaterial. Both possible senses of turning exist at **identically zero** angular momentum, including on all the approximating solutions. Neither an incoming spin convention nor an energy comparison separates them.

Here and below a limiting continuation describes what nearby ordinary motions approach. Newton's equations at the singular configuration do not furnish an outgoing initial velocity. The result does not prescribe what real bodies of positive size would do. There is no assertion that the six exhaust the possible limits.

## The zero-energy scattering family

Use (BA1) and the incoming equilateral pole $`R_+`$. Normalize centered Jacobi columns so at the start they form $`Y_0=\mathrm{Id}/\sqrt2`$, using a matrix with the two physical vectors as columns. The exact incoming motion is

```math
         X(t)=(1-3t/2)^{2/3}Y_0,\qquad 0\le t<2/3 .
```

At zero energy the shape, shape velocity and $`v`$ evolve independently of radius by (BA1). On the initial sphere take $`n=p`$ and let the two tangential components of $`w`$ vary with $`v=-\sqrt{1-|w|^2/4}`$. These data lift uniquely to centered velocities at the given positions with zero spin. At the equilibrium the resulting disk in the four-dimensional system is transverse to the local stable manifold. Indeed the latter is tangent to $`w=-l(n-p)`$ in the two horizontal components, where $`l=(\sqrt{13}-1)/4`$. The unstable rate is $`k=(1+\sqrt{13})/4`$.

Take the transverse $`R_+\to A_2`$ orbit verified in Theorem BA. At its small outgoing cut the first unstable amplitude is $`\epsilon=2^{-15}`$ and the second is $`\epsilon c_*`$, with $`c_*`$ in the certified direction interval. On this cut the initial disk after a long passage gives a curve tending in $`C^1`$ to the corresponding unstable-manifold curve. For clarity, use time $`\tau`$, make a local coordinate change straightening both invariant manifolds, and use the linearizing coordinates of the incoming series on the unstable one. Write the unstable coordinates as $`x`$, the stable ones as $`y`$. Then

```math
           x'=kx+O(|x||y|),\qquad y'=-ly+O((|x|+|y|)|y|).
```

The linear splitting uses $`x=(w+l(n-p))/(k+l)`$ in horizontal components. The initial disk is a graph over $`x`$. Prescribe time $`L`$ and final $`x=(\epsilon,\epsilon c_1)`$ with $`c_1`$ close to $`c_*`$. Integrate $`x`$ backwards and $`y`$ forwards as in (BA2). The contraction and end estimates there apply directly with no radial dependence. This also gives convergence with first derivatives in $`c_1`$.

By transversality, for every sufficiently large $`L`$ there is a choice $`c_1(L)\to c_*`$ for which the image belongs to $`W^s(A_2)`$. Indeed impose the stable graph condition after the fixed finite transport of length 44 from the cut. Its derivative in $`c_1`$ is nonzero at the limiting zero. Consequently the solutions approach $`A_2`$ forever, with the intervening compact segment following the checked connection. They avoid all binaries. Radius is positive at every finite $`\tau`$ and grows to infinity as $`\tau\to\infty`$, since $`v\to\sqrt{2U}`$. The physical time is therefore unbounded as well. The size of the initial perturbation can be read more precisely:

```math
 \begin{split}
 w_{1,2}(0)&=(k+l)e^{-kL}\epsilon\big((1,c_*)+o(1)\big),\\ \min r&=(C+o(1))e^{-L},\qquad C>0.
 \end{split} \tag{BB2}
```

For the first line, $`y(0)=O(|x(0)|)`$ and $`y`$ decays exponentially on the passage, so $`\int_0^L|y|\to0`$. Apply variation of constants to $`e^{-k\tau}x(\tau)`$ and use the coordinate differential at the initial point. For the second line, $`v+1`$ is quadratic in the angular perturbations near $`R_+`$. The two end estimates show that its integral over the long passage has a finite limit. The unique minimum is at $`v=0`$ on the ensuing compact piece. Indeed $`v`$ is increasing and the energy identity forces $`w\ne0`$ at $`v=0`$. Integration of $`r'=rv`$ from initial size one gives the assertion.

On any fixed physical interval short of $`2/3`$ the convergence to the incoming motion is ordinary continuous dependence. At every fixed positive outgoing radius the state in shape and speed tends to $`A_2`$, since its cut radius tends to zero and its forward residence time in the Euler stable chart tends to infinity. In that chart the remaining time below radius $`\delta`$ is bounded by $`C_0\delta^{3/2}`$ from $`dt=r^{3/2}d\tau`$ and the positive lower bound on $`v`$. The same bound applies on the initial part with $`v`$ negative and bounded away from zero. On the compact transition in scaled time, the physical duration tends to zero with the maximum size there. Cutting at radius $`\delta`$ on both sides and then letting $`\delta`$ tend to zero proves uniform convergence in position including $`2/3`$. The outgoing radial solution in the limit is

```math
           r(t)=\big((3/2)\sqrt{2U}\,(t-2/3)\big)^{2/3},
           \qquad U=5/(6\sqrt2),\qquad t\ge2/3 .
```

The convergence of the physical directions used here follows by horizontal lift. On the unit matrix sphere, zero spin implies $`\|Y'\|=|w|/2`$. This controls both infinite tails by integrable exponentials, uniformly on the chosen branch. The initial stable perturbation has vanishing integral. Thus the limiting frame at exit is the one obtained by lifting the verified face connection starting with $`Y_0`$ at its infinite past.

## The physical angle

In the chosen frame $`q_3-q_1`$ initially has argument $`60^\circ`$. The independent physical integration described below encloses the change in its argument at the finite cut 44 after departure, for the entire small interval of verified directions. For $`|\xi|\le1/2`$, the representative of this change modulo $`360^\circ`$ lies strictly between $`57.3805^\circ`$ and $`57.3825^\circ`$.

For the rest of the orbit use the stable graph calculation of Theorem BA, weighting the path norm by $`e^{\tau/8}`$ from this cut. The three convolution bounds now have denominators $`a+1/8,b-1/8,\gamma-1/8`$, so the contraction factor is less than $`.06`$. The initial stable norm is less than $`1/1600`$. Therefore the four normal-form coordinates in the real norm used there are bounded by $`d(\tau)=e^{-\tau/8}/1400`$. In particular $`|y|\le2d`$, $`|z|\le d`$, $`|y'|\le3.74d`$, $`|z'|\le1.14d`$, and $`|w|<4d`$ using $`x'=-(yy'+zz')/x`$.

Change Jacobi basis so that $`Y_1=(q_3-q_1)/(\sqrt2\,r)`$. Then $`|Y_1|^2=(1+x)/2>.99`$ and $`|Y_2|^2=(1-x)/2<1.3d^2`$. The change in argument is smaller still because horizontal motion satisfies

```math
 |\arg(Y_1)'|=\frac{|\det(Y_2,Y_2')|}{|Y_1|^2}
                    < 3d^2 .
```

Thus the tail contributes less than $`12/1400^2`$ radians, or $`.0005^\circ`$. This gives the positive sign in (BB1). Reflection exchanging the two outer labels followed by their relabeling preserves the initial equilateral motion and gives the negative sign. Cyclic symmetry gives the other two choices of the middle body. The three starting lines differ by multiples of $`60^\circ`$, whereas $`2\theta`$ is separated from every such multiple. This verifies that the six lines really are distinct even modulo $`180^\circ`$. $`\square`$

## An independent calculation in physical coordinates

The [physical audit](../../checks/research/audit_zero_spin.py) integrates neither the shape sphere nor the augmented polynomial field of Theorem BA. It takes the same rational interval of directions as input. The calculation uses ball arithmetic with 420 bits in Arb, a new partition and a separate propagation of errors. The two proofs share the dynamical argument at the ends. In particular a second program does not check the analytic passage lemma.

Use $`Y=X/r`$, $`P=\sqrt r\,\dot X`$ and $`v=\langle Y,P\rangle`$ as nine variables. In the next calculation the symbol $`V`$ means the potential evaluated directly on the normalized columns. Put

```math
 b_i=(\sqrt2,0)^t,\quad (1/\sqrt2,\sqrt{3/2})^t,\quad
        (-1/\sqrt2,\sqrt{3/2})^t,\qquad
 d_i=((Y b_i)^t Y b_i)^{-1/2},\qquad V=\sum d_i/6.
```

The square here is bilinear in the analytic extension. From Newton's equations and zero energy,

```math
        Y'=P-vY,\qquad P'=\nabla V+vP/2,\qquad
        v'=V-v^2/2.                                             \tag{BB3}
```

Use real Euclidean lengths for vectors and the corresponding Hermitian lengths when estimating complex increments. For matrix variables use the norm of the list of entries.

### Incoming series and residuals

Take $`s=e^{k\tau}`$ through the approach, ending at $`s=1`$. Start a polynomial of degree 25 at $`(Y_0,-Y_0,-1)`$ with first coefficient

```math
 Y_{[1]}=\frac{2^{-15}}{2\sqrt2}
          \begin{pmatrix}1&c+\delta\xi\\c+\delta\xi&-1\end{pmatrix},
 \qquad P_{[1]}=(k-1)Y_{[1]},\qquad v_{[1]}=0,
 \quad \delta=5\cdot10^{-25}
```

using $`c`$ from Theorem BA. These are the horizontal lifts of the specified first shape coefficients. The analytic lift exists near the pole. In a local rotation slice the horizontal rotation rate is an analytic function of shape and shape velocity vanishing at the pole. Its integral in $`s`$ has only a removable division by $`s`$ and the constant of rotation is chosen by $`Y_0`$. Equivalently, use the integral equation below with the given first two coefficients.

On the subsequent time cells use degree 48 and $`s`$ increasing linearly from zero to one. Retain two real polynomial vectors $`Z,T`$ per cell, representing the affine approximation $`Z+\xi T`$ for complex $`|\xi|\le1`$. Denote the field of (BB3) by $`F`$. Use the norms of

```math
        \mathcal D Z-h F(Z),\qquad
        \mathcal D T-h DF(Z)T
```

in each of the three blocks. Here $`\mathcal D=k s\,d/ds,\ h=1`$ on the approach and $`\mathcal D=d/ds`$ with $`h`$ the cell length thereafter. Time and parameter predictors use the coefficient equations but bounds come from substituting into the full equations. Each scalar polynomial is bounded by its absolute coefficient sum. This applies also to all products of polynomials in the residuals, without truncation. Combine the bounds in a block by the Euclidean norm. Write $`A,B,C`$ for the resulting bounds on $`T_Y,T_P,T_v`$.

For reciprocal lengths at the real center use the polynomial truncations $`p_i`$ of their Taylor series. With $`|\cdot|_1`$ denoting absolute coefficient sum, set

```math
 D=1.000001\max_i|p_i|_1,\qquad
 \eta=\max_i |p_i^2 (Z_Y b_i)^t Z_Y b_i-1|_1<10^{-10}.
```

The constant terms $`p_i(0)`$ are positive. Thus the real inverse lengths are at most $`D`$, and $`|d_i-p_i|\le D\eta`$ by factoring the difference of squares. Replacing the inverse lengths in the two displayed residuals costs in total at most

```math
 h\,100(1+\|Z_Y\|)^2 (1+A)(1+D^5)\eta
```

in each block, with the polynomial norm as above. For example, a power $`j\le5`$ costs at most $`jD^j\eta`$. The gradient terms are $`-x d^3`$ and their derivatives $`-a d^3+3x(x^ta)d^5`$ before multiplying by $`b_i^t/6`$, where $`x=Z_Yb_i`$, $`a=T_Yb_i`$. Using $`|b_i|=\sqrt2`$ bounds the coefficient of the last term by $`30\|Z_Y\|^2 A`$. The other terms fit in the displayed allowance.

The program checks $`AD<.0001`$ and works up to an additional error of $`.0002/D`$ in each block. Each gap then changes from its real center by less than $`.0005`$ times its length. On this complex neighborhood the branches are holomorphic and

```math
       \|\nabla V\|\le .72D^2,\quad
       \|D^2V\|\le1.1D^3,\quad \|D^3V\|\le20D^4 .                 \tag{BB4}
```

Indeed the inverse distance on a single gap has third derivative bounded by $`25D^4`$ from its three terms with coefficient 3 and one with coefficient 15, using $`|x^tx|\ge(1-2(.0005)-(.0005)^2)|x_{\rm center}|^2`$. The sum of the squared gap increments is three times the squared matrix increment since $`\sum b_i b_i^t=3\,\mathrm{Id}`$. Bound the third factor in each trilinear term by $`\sqrt2`$ times its input norm. This gives $`25\cdot3\sqrt2/6<20`$. The Hessian bound follows from the real bound $`D^3`$ by integration, and the gradient bound from the single-gap formula. Hence the discarded nonlinear source is bounded by $`h`$ times

```math
                   (CA,\ CB/2+20D^4 A^2,\ C^2/2+D^3 A^2).
```

Let $`e`$ be the three-component sum of the two residual bounds, algebraic allowance and nonlinear source.

On the initial series all bounds on the residuals hold with the extra factor $`s^2`$. The constant and first coefficients satisfy the equilibrium and linearized equations exactly. The reciprocal polynomials agree to these orders too, and $`T`$ has no constant term. These statements refer to the exact quantities enclosed by the coefficient balls. The program can include the roundoff bounds of even these vanishing coefficients in the sums. Throughout this first polynomial the change from the equilibrium including the affine term is less than $`.0001`$ in each block. Use the maximum block norm with divisors $`(1,.78,.48)`$. On the additional ball of radius $`10^{-12}`$, the Lipschitz constant in this norm is at most $`2.28`$. Indeed the bounds in (BB4) may use $`1.001`$ for the inverse lengths here, and the gradient bound improves to $`.501`$ by its equilibrium norm $`1/2`$ and the Hessian bound. The block row sums after weighting are at most

```math
 1.001+.78+1.001(.48),\quad
 [1.1(1.001)^3+.501(.78+.48)]/.78,\quad
 [.501+1.001(.48)]/.48 .
```

Integrate the error from $`s=0`$ with kernel $`1/(ks)`$, dividing the norm by $`s^2`$. The contraction constant is at most $`2.28/(2k)`$ and the solution is bounded by $`50\|e\|s^2`$ since $`2k-2.28>.02`$. This radius passes the $`10^{-12}`$ test. Uniqueness on the small end identifies the solution with the analytic lift and continues it through the cut.

### Signed error growth and observations

On a regular cell, let $`v_-,v_+`$ bound the real part of the radial speed and let $`Y_+,P_+`$ bound the block norms, including the affine term and the additional error allowance. The component norms of the error satisfy the upper differential comparison with matrix

```math
 M=\begin{pmatrix}
     -v_- & 1 & Y_+\\ 1.1D^3& v_+/2 & P_+/2\\ .72D^2&0&-v_-
   \end{pmatrix}.
```

This follows by integrating the differential along the segment between prediction and solution. In the diagonal scalar terms only the real part affects a norm derivative. The comparison also holds as an upper right derivative at a vanishing component. Apply the exponential of the augmented matrix with blocks $`(hM,e)`$ and bottom row zero to the initial error bounds augmented by a final 1. The first three outputs bound the errors at the next endpoint. Multiplication by $`\exp(h(|v_-|+|v_+|))`$ also bounds them throughout the cell, by shifting the matrix diagonal until it is entrywise nonnegative. This larger bound is tested against $`.0002/D`$, closing the comparison by first exit. At each join replace both polynomial endpoint values by ball midpoints, adding all radii in each block to its error.

Every cell has $`D<46`$, giving normalized gaps above $`.021`$. The signed area coordinate is computed by the quadratic determinant, retaining its polynomial central value, bounding the linear term by coefficient sums and adding the products of all remaining errors. If zero is possible, test eight subcells with the area derivative from (BB3) and the three squared gaps. The crossing and monotonicity tests use the same geometric criterion as in Theorem BA, allowing also a monotone group with equal bracketing signs and no crossing. At the terminal cut use $`n=n(Y)`$ and $`w=Dn(Y)P-2vn`$. For a bilinear component of norm one at affine inputs with centers $`a,b`$, linear terms $`u,v_1`$ and errors $`e_a,e_b`$, the remainder is at most

```math
 (\|a\|+\|u\|+e_a)e_b+(\|b\|+\|v_1\|)e_a+\|u\|\|v_1\| .
```

This gives the four projected intervals in the stable graph test. Directional first-order interval series on its whole cube independently check the local derivative rows. Cauchy's estimate doubles the remainder bounds for derivatives on $`|\xi|\le1/2`$.

Run the check with the locked Python dependencies and assertions enabled.

    python3 checks/research/audit_zero_spin.py

The calculation gives 729 time cells and 806 area tests, with the same list $`32132222222`$. The opposite-sign margin against the stable graph exceeds $`7\cdot10^{-6}`$ and the negative derivative margin exceeds $`1.4\cdot10^{-5}`$. The final angle interval is computed from the physical gap itself. Only the analytic tail estimate is added to reach (BB1).
