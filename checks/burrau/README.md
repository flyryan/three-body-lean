# An independent calculation for Burrau’s triangle

[The physical result](../../docs/Burrau.md) · [Full kernel proof](../../docs/Kernel.md) · [Integer program](run.py) · [Check the arithmetic](#additional-checks) · [Spatial launch errors](spatial/README.md)

Starting at rest, the body of mass 3 escapes permanently. The bodies of masses 4 and 5 stay together. All three mutual distances stay at least $`1/2500`$ for all time.

This is a computer-assisted proof for [the specified initial condition](https://lefttosolve.com/physics/p/pythagorean-three-body-problem-escape-proof). A finite calculation proves that the exact solution reaches an escape region at time 72. An energy, acceleration and torque estimate then keeps it there forever. The large number of close encounters matters only in the finite calculation.

Research direction by Ryan Duff. The argument, implementation and checks were developed with substantial AI assistance from OpenAI Codex. The Lean proof uses a different computation to reach time 72. This Python implementation and the proof of its error estimates are separate from that formalization. The estimates and their translation into code are open to independent review.

## Reproduction

```sh
cd checks/burrau
python3.12 -I -S -B run.py
```

Run these two commands from the repository root. The program computes directly from the initial triangle. It reads no files and needs only the standard library. It uses arbitrary-precision integers, exact integer square roots and directed rounding. No decisions use floating point. Every failed check raises an exception, including under Python's `-O` option. The last line on success is

```json
{"interval": ["1", "1"]}
```

The final two ones mean the answer to the escape question is yes. The first line reports the number of steps, a common denominator and integer numerators for a distance lower bound and two final error upper bounds. The distance bound covers **every real time** on the finite interval. The errors are coordinatewise for the relative positions and physical velocities. For an independent comparison, the expected step count is 3,895, the denominator is $`2^{160}`$ and the respective numerators are

```text
588223671997479156948683909670069661030325408
979784634271135904541531702
5672541800828536163881057503
```

No part of the program assumes these answers. This proof uses ordinary Cartesian motion throughout. The verified positive lower bounds on the distances let us avoid any rule for continuing through a collision.

## 1. The state at time 72 and why it suffices

Use $`G=1`$, masses $`3,4,5`$, and positions

```math
A=(1,3),\quad B=(-2,-1),\quad C=(1,-1).
```

All initial velocities are zero. The center of mass is zero. The total energy is $`E=-12/5-15/4-20/3=-769/60`$. Define

```math
\begin{gathered}
x=C-B,\qquad y=A-(4B+5C)/9,\\[5pt]
u=\dot x,\quad v=\dot y,\quad r=|x|,\quad R=|y|.
\end{gathered}
```

Here $`|\cdot|`$ is Euclidean length for vectors. Write $`J=x_0u_1-x_1u_0`$, the specific angular momentum of the inner pair. The program proves the following boxes at time 72. Decimals here are exact rationals.

| Vector | First coordinate | Second coordinate |
|---|---|---|
| $`x`$ | $`[-0.87,-0.85]`$ | $`[0.12,0.14]`$ |
| $`y`$ | $`[10,11]`$ | $`[31,32]`$ |
| $`u`$ | $`[-2,-1.98]`$ | $`[0.68,0.70]`$ |
| $`v`$ | $`[0.7,0.8]`$ | $`[2.1,2.3]`$ |

Thus $`0<r<2`$, $`32<R<34`$, and $`y\cdot v\ge 7+65.1>2R`$, so $`\dot R>2`$. Also $`J\le-0.85(0.68)+0.14(2)=-0.298<-1/4`$.

**Escape estimate.** Continue forward while $`r<2`$, $`\dot R>3/2`$, and $`|J|>1/6`$. The two outer lengths are at least $`R-2`$, and $`R\ge32+(t-72)`$. Conservation of energy in these coordinates gives

```math
\frac{10}{9}|u|^2+\frac{9}{8}|v|^2
 = E + \frac{20}{r}+\frac{12}{|y+5x/9|}+\frac{15}{|y-4x/9|}.
```

The two outer terms sum to at most $`27/30`$. Since $`E<-12`$, this forces $`r\le20/(12-27/30)<2`$. It also gives $`J^2\le r^2|u|^2\le18r`$, hence $`r>1/648`$.

Put $`g(z)=z/|z|^3`$. Subtracting the center acceleration of the pair from that of A gives

```math
\ddot y=-\frac{12}{9}\left(4g(y+5x/9)+5g(y-4x/9)\right).
```

The tangential contribution to $`\ddot R`$ is nonnegative, so $`\ddot R\ge-12/(R-2)^2`$. Integrating this estimate to any later time costs at most $`12/30`$. Therefore $`\dot R>1.6`$.

In $`\ddot x`$, the internal term $`-9g(x)`$ contributes zero torque. The external term is $`3(g(y-4x/9)-g(y+5x/9))`$. Throughout the straight segment between the two arguments the radius is at least $`R-2`$. The Euclidean operator norm of $`Dg(z)`$ is $`2/|z|^3`$. Thus

```math
|\dot J|\le 6r^2/(R-2)^3 \le 24/(30+t-72)^3 .
```

The total possible change is at most $`12/30^2`$. In particular $`|J|>1/4-12/30^2>1/6`$. Each of the three conditions has a strict margin. A finite endpoint of ordinary existence is also impossible, since the distances stay positive uniformly, velocities stay bounded by energy, and positions stay bounded over finite time. The ordinary smooth ODE continuation theorem applies.

Consequently $`R(t)\ge32+\tfrac32(t-72)`$ and $`1/648<r(t)<2`$ for $`t\ge72`$. On $`[0,72]`$ boundedness follows by continuity. Reversing time gives the same conclusions at the other end of time by the zero initial velocities and uniqueness. This proves the claim once the finite calculation is justified.

## 2. What is enclosed on one step

For the computation use the four real components of $`q=(B-A,C-A)=(a,b)`$ and write $`c=b-a`$. Subtract the acceleration of A from those of B and C to get

```math
\ddot q=f(q)=
 \begin{pmatrix}
 -7g(a)-5g(b)+5g(c)\\[3pt]
 -4g(a)-8g(b)-4g(c)
 \end{pmatrix}.
```

The initial values are $`q=(-3,-4,0,-4)`$ and $`\dot q=0`$. The zero center of mass recovers absolute positions uniquely, with $`A=-(4a+5b)/12`$. Thus the reduced equation represents the original Newton equations. The plane is invariant.

The code stores a center $`(q_*,v_*)`$, a positive velocity scale $`\tau`$, eight columns of a matrix $`Q`$, and eight nonnegative radii $`r_i`$. At a step boundary the true solution satisfies

```math
\binom{q-q_*}{\tau(\dot q-v_*)}=Q\alpha,\qquad |\alpha_i|\le r_i .
```

At the start $`Q=I`$ and all radii vanish. Changing the frame after each step keeps the correlations between position and velocity errors through close approaches.

The proposed physical time step is $`h=H/S>0`$, with $`S=2^{160}`$. On this step set $`z=(t-t_0)/h`$ and use a prime for $`d/dz`$. Thus $`q''=h^2 f(q)`$. The program constructs a four-component polynomial $`P`$ and a $`4\times8`$ matrix polynomial $`Z`$. Write the true solution as

```math
q=P+Z\alpha+w.
```

The starting position is exact in this expression, so $`w(0)=0`$. The following bounds suffice. Use maximum absolute component for four-vectors, maximum absolute entry for $`Z`$, and the induced maximum row sum when applying a matrix.

* $`|Z_{ij}(z)|\le B_*`$, so $`\|Z\alpha\|_\infty\le d=B_*\sum r_i`$.
* For each component, the starting velocity mismatch $`|P'_i(0)-h(v_*)_i|`$ plus the integral on $`[0,1]`$ of $`|P_i''-h^2 f_i(P)|`$ is at most $`p_*`$.
* For each matrix entry, the mismatch of $`Z'(0)`$ from $`(h/\tau)Q_{\rm velocity}`$ plus the integral of $`|[Z''-h^2 Df(P)Z]_{ij}|`$ is at most $`z_*`$.
* Each edge along $`P`$ has length at least $`a_*>0`$.

Sections 3–4 show where these bounds come from. Here is how `step` uses them.

Choose $`g_*= \lfloor 63Sa_*/64\rfloor/S`$. Require $`132 h^2\le g_*^3`$. A change of size $`d`$ in the maximum component of $`q`$ changes the edge lengths by at most $`2\sqrt2 d<3d`$ for $`d>0`$. Where all edges along the comparison segments have length at least $`g_*`$, the maximum row sum of $`Df`$ is at most $`66/g_*^3`$. Indeed the row norm of $`Dg`$ is at most $`2\sqrt2/|z|^3`$, and the larger sum of absolute weights, counting the difference edge twice, is $`7+5+10=22`$.

Differentiating $`g`$ twice gives $`|D^2g(z)[v,v]|\le24|v|^2/|z|^4`$ by the triangle inequality. In fact the three contributions are $`-6v(z\cdot v)/|z|^5`$, $`-3z|v|^2/|z|^5`$ and $`15z(z\cdot v)^2/|z|^7`$. With Taylor's factor $`1/2`$ the nonlinear remainder of $`f(P+Z\alpha)`$ is at most $`800d^2/g_*^4`$ per component. The larger coefficient is bounded by $`12(7\cdot2+5\cdot2+5\cdot8)=768`$.

Set, rounding upward,

```math
L=p_*+z_*\sum r_i+800 h^2 d^2/g_*^4,\qquad \rho=2L.
```

The program checks $`3(d+\rho)<a_*-g_*`$. Until $`\|w\|_\infty`$ reaches $`\rho`$, all the comparison segments have the required clearance. Integrating the error equation, using the Taylor remainder at $`P+Z\alpha`$ and the Lipschitz bound from there to $`P+Z\alpha+w`$, yields

```math
\begin{gathered}
\|w'(z)\|_\infty\le L+\tfrac12\int_0^z\|w(s)\|_\infty\,ds,\\[5pt]
\|w(z)\|_\infty\le L+\tfrac14\sup_{0\le s\le z}\|w(s)\|_\infty .
\end{gathered}
```

The latter is at most $`3\rho/4`$ at a putative first exit, a contradiction. The positive clearance and bounds on position and velocity permit ordinary continuation through the whole step. Hence both errors are at most $`\rho`$ and every distance exceeds $`g_*`$ on it.

## 3. Position and force residuals

This section uses **raw integer coefficients** until a division by $`S`$ is shown. The names in parentheses match `run.py`. The operation `up(a,b)` is the ceiling of $`a/b`$ with $`b>0`$. For a polynomial $`V`$ write $`|V|_1=\sum |V_i|`$ and

```math
T_n(U,V)=\sum_{i+j\ge n}|U_i||V_j|.
```

The functions `size` and `tail` compute these by absolute values and suffix sums. On the unit interval $`|V|_1`$ bounds the supremum. The integral of the absolute value of the part of $`UV`$ of degree $`\ge n`$ is at most $`T_n(U,V)/(n+1)`$, by integrating each monomial. `conv` computes a single product coefficient. `square` exploits symmetry in the square of one polynomial.

**Position polynomial.** Write $`p=SP`$ and $`N=76`$. `polynomial` sets $`p_0`$ to the stored integer center and $`p_1`$ to the floor of $`h`$ times the stored integer velocity. At each order $`n=0,\ldots,N-1`$ it constructs the force and sets the next position coefficient by the acceleration equation. The difference edge is always formed by exact subtraction. The degree of $`p`$ is $`N+1`$.

**Inverse cube.** For the two raw coordinate polynomials $`X,Y`$ of a single edge let $`D=X^2+Y^2`$. Only the first $`N`$ coefficients of $`D`$ are needed exactly. The remaining absolute sum is at most `extra` $`=T_N(X,X)+T_N(Y,Y)`$. With $`V=\sum_{i=1}^{N-1}|D_i|+\text{extra}`$ the checked integers

```math
a=\lfloor\sqrt{D_0-V}\rfloor>0,\qquad b=\lfloor\sqrt{D_0+V}\rfloor+1
```

give $`a^2\le D(z)\le b^2`$. The minimum of the three $`a/S`$ gives $`a_*`$.

The raw target inverse cube is $`W_*=S^4 D^{-3/2}`$, since the physical edge length is $`\sqrt D/S`$ and $`W`$ also carries one factor $`S`$. Use

```math
\begin{gathered}
W_0=\left\lfloor\sqrt{S^8/D_0^3}\right\rfloor,\\[5pt]
W_n=\left\lfloor-\frac{\sum_{j=1}^n(2n+j)D_jW_{n-j}}{2nD_0}\right\rfloor,\\[5pt]
1\le n < N.
\end{gathered}
```

Taking the integer quotient before the integer square root preserves its floor. To bound the error of this finite polynomial, use

```math
(D^{3/2} W)'=\sqrt D\left(DW'+\tfrac32D'W\right).
```

For the coefficient of $`z^{n-1}`$ inside the parentheses, flooring leaves an error of magnitude at most $`nD_0`$ when $`1\le n<N`$. In the integral this costs at most $`D_0`$ per order. For $`n\ge N`$, each product with $`i+j=n`$ costs at most $`(3i/2+j)/(i+j)\le 3/2`$ times $`|D_iW_j|`$ after integration. Including the initial error, `edge_bounds` uses the valid bound

```math
|W-W_*|\le E_W =
 \left\lceil\frac{b}{a^3}\left(
 ND_0+2\left[T_N(D_{< N},W)+\text{extra}\,|W|_1\right]\right)\right\rceil .
```

This argument uses only the residual on the real segment. It needs no assumption about a complex radius of convergence.

**Force.** The physical edge force component is $`XW_*/S^2`$. After multiplying by $`h^2`$ and converting to raw units for $`p''`$, it becomes $`H^2 XW_*/S^3`$. The raw integrated error per coordinate from using the product $`XW`$ only through degree $`N-1`$ is bounded by

```math
E_f=\left\lceil\frac{H^2}{S^3}
 \left(|X|_1 E_W+\left\lceil T_N(X,W)/(N+1)\right\rceil\right)\right\rceil ,
```

and likewise for $`Y`$. The sums of absolute weights in the two lines of $`f`$ are 17 and 16. Each $`p_{n+2}`$ is obtained by dividing the degree $`n`$ force by $`(n+1)(n+2)`$ and flooring. Its contribution to the integrated acceleration residual is at most $`n+2`$ in raw units. Accounting for the initial derivative flooring too, `base` gives

```math
S p_*=1+N(N+3)/2+17\max E_f .
```

All bounds concern the actual finite polynomials, including rounding and discarded coefficients.

## 4. Transporting the initial error

**Derivative of one force.** Put $`M=17`$. For raw edge coordinates $`X_i,X_j`$ define $`B=D\delta_{ij}-3X_iX_j`$. An entry of the raw scaled derivative $`S h^2 Dg`$ is $`h^2 B W_*/D`$. In `edge_jacobian` the polynomial $`U`$ of degree $`<M`$ approximating this entry is obtained by coefficient division of $`h^2 BW`$ by $`D`$ with floor rounding. For each degree $`<M`$ the coefficient residual in $`DU-h^2 BW`$ is at most $`D_0`$ in absolute value. The code bounds the omitted absolute sums for $`D,B`$ by

```math
\begin{gathered}
e_D=\sum_{j=M}^{N-1}|D_j|+\text{extra},\\[5pt]
e_B=\delta_{ij} e_D+3T_M(X_i,X_j).
\end{gathered}
```

It follows that the integral of the absolute derivative error in raw units is at most

```math
\frac{1}{a^2}\left(
 M D_0+\frac{t_{DU}+h^2 t_{BW}}{M+1}
 +h^2(|B_{< M}|_1+e_B)E_W\right),
```

where $`t_{DU}=T_M(D_{<M},U)+e_D|U|_1`$ and $`t_{BW}=T_M(B_{<M},W)+e_B|W|_1`$. The code uses ceilings in these sums and divisions.

**Assembly.** With $`A_1,A_2,A_3`$ the three $`2\times2`$ raw derivative polynomials, the $`4\times4`$ raw polynomial returned by `jacobian` is

```math
J_p=\begin{pmatrix}
 -7A_1-5A_3 & -5A_2+5A_3\\[3pt]
 -4A_1+4A_3 & -8A_2-4A_3
 \end{pmatrix}.
```

The maximum over rows of the sum of the integrated absolute entry errors relative to $`S h^2 Df(P)`$ is at most 44 times the largest edge entry error. The factor counts two columns per block and at most $`7+5+5+5=22`$ in absolute weights. This bound is `err`.

**Eight columns.** Write $`Z_p=SZ`$. In `tangent` the constant coefficient is the position part of $`SQ`$. The linear coefficient is the entrywise floor of $`S(h/\tau)Q_{\rm velocity}`$. Here `prev` stores $`S\tau`$. The remaining coefficients through degree $`M+1`$ are

```math
(Z_p)_{n+2}=\left\lfloor\frac{[J_p Z_p]_n}{S(n+1)(n+2)}\right\rfloor,\quad 0\le n < M.
```

Let $`j_k`$ be the maximum absolute row sum of coefficient $`k`$ of $`J_p`$, and $`s_k`$ the maximum absolute entry of coefficient $`k`$ of $`Z_p`$. Set `bound` $`=\sum s_k=S B_*`$. The code's `loss` is

```math
S z_* = 1+M(M+3)/2+
 \left\lceil\frac{\text{err}\cdot\text{bound}
 +\lceil T_M(j,s)/(M+1)\rceil}{S}\right\rceil .
```

The terms cover the initial derivative, coefficient flooring, the derivative error multiplied by the maximum column size, and the entire high-degree product. The same integral argument as for $`p`$ applies to each entry. Thus the quantities `disp` and `rad` in `step` are upward-rounded $`Sd`$ and $`S\rho`$ in Section 2. In particular `nonlin` is the ceiling of $`800H^2\,\text{disp}^2 S/\text{safe}^4`$ since `safe` is $`Sg_*`$.

## 5. Returning to physical time and changing the frame

At the right endpoint use center $`P(1)`$, physical velocity $`P'(1)/h`$ floored to the $`1/S`$ grid, and next velocity scale $`8h`$. The signed columns of the linear part are

```math
C_*=\binom{Z(1)}{8Z'(1)} .
```

By Section 2 the scaled state error lies in $`C_*\alpha+\xi`$, with $`|\xi_i|\le \rho`$ for the first four coordinates and $`|\xi_i|\le 8\rho+8h/S`$ for the last four. The extra term covers velocity flooring.

`basis` proposes a matrix $`U`$ by integer Gram–Schmidt. Its accuracy need not be presumed. `rebox` verifies

```math
\eta=\|I-U^\top U\|_\infty<1/2
```

where the matrix norm is the induced maximum row sum. This makes $`U`$ invertible. For $`e=C_*\alpha+\xi`$ it computes componentwise bounds $`b_i`$ on $`|(U^\top e)_i|`$ by applying the triangle inequality **after** taking the signed products $`U^\top C_*`$. The inverse series gives

```math
|(U^{-1}e)_i|\le b_i+2\eta\max_j b_j ,
```

since $`\|(U^\top U)^{-1}-I\|_\infty\le\eta/(1-\eta)`$. The stored `eta` is scaled by $`S^2`$. The new radii round this expression up. This proves the boundary assertion of Section 2 inductively.

The choice of step is a proposal based on the shortest center distance. Every selected step has to pass all the checks. The integer clock starts at 0, increases by $`H`$, and stops at exactly $`72S`$. `check` also requires $`2500\,\min \text{safe}\ge S`$.

Finally, `endpoint` bounds the component errors by $`\sum r_i`$ times the largest absolute entry of the corresponding four rows of the final frame, dividing the velocity bound by $`\tau`$. The linear forms $`x=b-a`$ and $`y=-(4a+5b)/9`$ amplify these errors by at most 2 and 1 respectively. The same holds for their derivatives. All eight inclusions in the table are tested by integer cross multiplication. Those inclusions complete the input to the permanent escape estimate of Section 1.

## Additional checks

The small program above needs no packages. These optional tests use Python 3.12 and python-flint 0.9.0. From the repository root, with that package installed, run

```sh
python3.12 -I -S -B -O checks/burrau/run.py > integer.out
python3.12 -B checks/burrau/audit.py --save full.json
python3.12 -B checks/burrau/controls.py --data full.json --log integer.out
python3.12 -B checks/burrau/compare.py --first full.json --second changed.json --make
```

* [Audit](audit.py) checks all 3,895 steps. It forms the full polynomial residuals, including the coefficients omitted in the shorter bounds, and checks the changes of basis with exact matrix inverses. It reuses the short program to generate the steps.
* [Controls](controls.py) includes 3,000 exact arithmetic trials, 23 deliberate failures and 256 corner checks. The finite set of corners is a diagnostic. Section 1 treats the whole box.
* [Comparison](compare.py) changes the step selection, precision and polynomial orders. The 4,500 new steps give overlapping final intervals in all eight relative coordinates. To compare both with the large Lean run, save that run's standard output as `burrau.out` and run

```sh
python3.12 -B checks/burrau/compare.py --first full.json --second changed.json --lean burrau.out
```

Agreement checks the computations against one another. The proof of coverage between step boundaries is the subject of Sections 2–5.
