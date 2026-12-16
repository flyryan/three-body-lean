# Rotation at zero angular momentum

[Subject index](README.md#exact-lineups-and-close-approaches) · [Reader’s guide](../LineupSequences.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

<details>
<summary>Definitions and results used below</summary>

* [P · Returns near collision with unequal masses](unequal_returns.md)

</details>

There is a physical distinction between the two signs of the intermediate equilateral shape in a long sequence of near-collisions. It persists at the **large** part of the next excursion. This section computes that distinction, including the effect of an intermediate binary on the reference connection. We use the notation and the two transverse connections of Theorem P.

**Theorem AR.** Take the base masses $`1+\delta,1-\delta`$ and the third mass $`1/8`$. For all sufficiently small nonzero splits, a transverse incoming Lagrange collapse can be approximated, with the placement and negative energy held fixed as in Theorem P, by transverse collapses making one additional Euler excursion. Either orientation of the **next** incoming Lagrange endpoint is available. In the limit of successively long passages in the logarithmic coordinate, the signed change in direction of the labeled base vector from one Euler excursion to the next is $`\phi(\delta)`$ or $`-\phi(\delta)`$ according to the intervening orientation. Here the angle is in radians,

```math
                 \phi(0)=0,\qquad .04<|\phi'(0)|<.06 .
                                                               \tag{AR1}
```

In particular there is an open set of triples of strictly unequal masses where the two choices can be distinguished by one fixed Cartesian measurement near the top of the next excursion. They can be repeated with errors as small as prescribed at successive steps. All the positive-radius passages can be taken binary-free.

The small split in this result is an existence range. Its width is not estimated. In (AR1) the quantities at zero are understood through the regularized connection.

## Lifting the shapes

Use a plus and a minus to label the two orientations of the equilateral point. Reflection in the physical plane gives $`R_\pm\to A`$ and $`Q_\pm\to A`$ in the notation of Theorem P. The proof of (P11)–(P13) takes the departing connection $`R_s\to A`$ on the first sheet and the reverse of $`Q_{s'}\to A`$ on the second, independently. Both normal vectors in (P11) are nonzero for either choice. The central matrix and its distortion bound are unchanged. This gives the choice of the next sign $`s'`$ claimed in the theorem.

We describe carefully what is transported. Use complex planar mass-normalized Jacobi columns $`(X_1,X_2)`$ on the unit sphere of $`\mathbb C^2`$, with $`X_1`$ along the labeled base gap. Zero angular momentum gives the horizontal lift

```math
                 \mathop{\mathrm{Im}}\nolimits\sum\overline X_i\,dX_i=0.
```

An Euler homothety has a constant lift on its positive-radius arc. Between two such arcs the limiting shape path is the loop at the Euler shape consisting of the reverse of $`Q_s\to A`$, followed by $`R_s\to A`$. At the common equilateral shape only the sign of the radial velocity differs. The relevant angle is the rotation of the horizontal lift around this loop. For a single incoming collapse define its prospective Euler direction by lifting the actual path to its terminal equilateral shape and then the chosen $`R_s\to A`$. The finite tail integral at a hyperbolic endpoint converges by exponential convergence of the shape.

For clarity, in a sequence of the approximating solutions of the return lemma, the labeled base direction converges on every compact subarc of the added positive-radius excursion to this prospective direction. The prospective direction of the new collapse converges to that same direction plus the loop angle for $`s'`$. Physical time is translated by the original collision time. Indeed, on compact connecting pieces the lifts converge by finite-time continuity. In each long passage the middle, with log distances at least $`d`$ from both ends, has shape arclength at most $`C e^{-cd}`$ by (P9) and the shape equations. Horizontal lift has the same length in the kinetic metric. On the two end pieces convergence follows from (P9), also on a final stable tail by its exponential estimate. These arguments give the asserted limiting lifts in the same physical frame. The time convergence follows as in (P8). This formulation permits any finite number of successive choices with summably small angular and timing errors. Reflection reverses the angle.

## Variation of the loop angle

In the coordinates $`(n,b,z)`$ of Theorem P the curvature used for horizontal transport is half the oriented unit sphere area form, up to sign. For example take the section

```math
      X_1=\cos(\eta/2),\qquad X_2=e^{i\psi}\sin(\eta/2)
```

with $`n=\cos\eta`$, $`b+iz=\sin\eta\,e^{i\psi}`$. Its connection form is $`\sin^2(\eta/2)\,d\psi`$. Taking the exterior derivative gives the stated factor. This is the geometric phase for three bodies, see [Montgomery](https://arxiv.org/abs/dg-ga/9510005). The formula for a varying closed loop follows also by subdividing the intervening strip into charts and canceling the internal edges. There is no endpoint contribution for a moving common base point.

At $`\delta=0`$ the entire loop is on the same meridian and retraces its net angular advance, with $`\theta`$ ranging within $`[-\pi/2,L]`$. Its horizontal rotation is zero modulo $`2\pi`$. The regularized connections depend analytically on $`\delta`$, including on compact pieces in the chart (P3). One can differentiate the loop area using these parametrizations. The middle of each connection is compact. At either end the distance and speed decay exponentially in the end parameter. Derivatives with respect to mass differ from the limiting equilibrium derivatives by exponentially decreasing terms, with a possibly smaller exponent, by the local stable and unstable graph equations. Thus the area derivative is absolutely integrable and the endpoint truncations converge with their first derivatives.

On the positive-orientation meridian write $`\beta=\sqrt{17}\,\partial_\delta b`$ as in (P6). The vector along the meridian is $`N=(\cos2\theta,0,\sin2\theta)`$. Then

```math
   \tfrac12 N\cdot(\partial_\delta N\times dN)
       =\beta\,d\theta/\sqrt{17},\qquad
   |\phi'(0)|=\frac{|I_R-I_Q|}{\sqrt{17}},\quad
   I_R=\int_{R\to A}\beta\,d\theta,\quad I_Q=\int_{Q\to A}\beta\,d\theta .
                                                              \tag{AR2}
```

Here the two integrals follow the actual changes of direction, including any oscillations. The chart (P3) makes the integrand smooth at the base binary. Along $`y=0`$ the integrand there is
$`8t^2Y_1\,dt/(1+t^4)^2`$ with $`Y_1=\sqrt{17}\,\partial_\delta y`$.

## Enclosing an infinite-interval variation

The real-ball verifier (`verify_geometric_phase.py`) proves

```math
             -.94 < I_R<-.88,\qquad -1.13 < I_Q<-1.08,
```

and checks (AR1) directly with the unrounded intervals. We give the details because a forward integration of a guessed unstable variation can grow rapidly on these connections.

Both legs start at $`\theta=L`$ with $`\theta`$ decreasing. In $`s=L-\theta`$ take $`\epsilon=2^{-14}`$. Write $`v_0=-\ell`$ on the $`R`$ leg and $`+\ell`$ on the $`Q`$ leg. The radial solution satisfies

```math
           4v_s^2+v^2=2V(L-s),\qquad
           v=v_0+b_2s^2+O(s^3),\quad
           16b_2^2+2v_0 b_2=V_{\theta\theta}(L),\quad b_2>0 .
```

This follows from the local analytic unstable curve on the meridian, with nonzero angular eigenvector component and increasing $`v`$. Compute the coefficients through degree 36 by equating powers. Let $`p`$ be that polynomial. Bound the residual of the scalar equation divided by $`s^2`$ by $`e`$, summing the absolute interval coefficients through degree 72 and bounding the potential tail from degree 72 by $`8(64\epsilon)^{72}/\epsilon^2`$. Indeed on $`|s|\le1/64`$, $`|\cos(2L-2s)-.7|<.04`$ and $`|2V|<4`$. The calculation checks $`e<2^{-220}`$, $`|p-v_0|+es^2\le2s^2`$ and $`16p_s/s-4>2`$ throughout the positive segment. Thus $`p\pm es^2`$ have positive derivatives and strict residuals of opposite signs, since their linear residual changes divided by $`s^2`$ are $`\pm e(16p_s/s+2p)`$ and the quadratic terms are at most $`17e^2`$. They start on opposite sides of the true solution by its Taylor expansion. A first contact is impossible. This encloses $`v`$ at the cut.

Outside the binary chart the transverse equation is $`\beta''+v\beta'/2=J\beta+F`$ in $`\tau`$, as in (P2) and (P6). On the omitted initial tail choose a solution of

```math
             q'=J-vq/2-q^2
```

in $`[1,2]`$ on the $`R`$ leg, $`[1/2,1]`$ on the $`Q`$ leg. The inequalities at the two faces are verified throughout. Existence follows by starting farther and farther back and passing to a compact limit. For $`j=\beta'-q(\beta-1.7)`$ the equation is

```math
        j'=-(q+v/2)j+1.7J+F .
```

The bounded solution has $`|j|<.01`$ since $`q+v/2>.3`$ and $`|1.7J+F|<.0025`$. The derivative at the initial equilibrium has $`\beta=1.7`$, by the equilateral condition in (P6). Thus at the cut use the affine boundary relation with independent slack $`|j|\le.01`$.

Both legs enter the trapped sector at $`\theta_* =2\arctan(1/6)`$ with $`v>\ell`$, increasing $`\theta`$ for the $`R`$ leg and decreasing for $`Q`$. The $`R`$ leg has previously passed through the chart (P3) from $`t=-3/2`$ to $`3/2`$. Continue in $`\tau`$ for $`T\ge24`$ units from that entry, which is now set to $`\tau=0`$. Throughout the trapped sector $`|\theta|\le L,\ v\ge\ell`$ the checks give $`J>.8`$, $`-4J<F<0`$. The bounded variation tends at infinity to the equilibrium derivative $`-F/J`$ there. By the scalar maximum principle,

```math
             |\beta(\tau)|\le4+|\beta(0)|e^{-.7\tau}.
```

Indeed the positive bounding function is a strict supersolution for both signs in the operator $`-\partial_\tau^2-(v/2)\partial_\tau+J`$. Hence $`|\beta(T)|\le4+.01|\beta(0)|`$.

The linear boundary calculation below proves $`|\beta(0)|\le30+.1|\beta(T)|`$, giving $`|\beta(T)|<5`$. It also gives $`|\beta|<3`$ at the initial cut. Integration backward from that cut using the relation with $`q,j`$ gives $`|\beta|\le4`$ on the initial tail. Its omitted integral costs at most $`4\epsilon`$.

On the final tail let $`w=\theta'`$ and

```math
 W=V(0)-V(\theta)+w^2/2+.3\theta w+.075v\theta^2 .
```

Here $`V(0)`$ means the potential at $`\theta=0`$. At $`\tau=T`$ the checks give $`|\theta|<.02`$, $`v>1.38`$ and $`3.2\theta^2+.65w^2<10^{-6}`$. For $`|\theta|\le.02`$, the bounds $`4\le -V_\theta/\theta\le5`$ (extended at zero) and $`1.38<v\le1.46`$ give

```math
 \begin{split}
 1.8\theta^2+.35w^2&\le W\le3.2\theta^2+.65w^2,\\ W'&=(.3-v/2)w^2+.3\theta V_\theta+.0375\theta^2w^2\le-W/3 .
 \end{split}
```

The small sector therefore persists. As $`|\beta|\le5`$ for $`\tau\ge T`$, the remaining integral costs at most $`30\sqrt{W(T)/.35}`$.

### Finite calculation between the tails

The independent variables, in increasing order on the applicable pieces, are $`L-\theta`$, the binary coordinate $`t`$, $`\theta`$, and finally $`\tau`$. Use the radial equations, the inhomogeneous transverse equations from Theorem P and a fourth component for the accumulated integral. The other three components are $`(\beta,\beta',1)`$ or $`(Y_1,Y_2,1)`$ in the binary chart. The changes of basis are (P5), with the same mass factor on both sides. The scalar speed squares use the factored potential difference in Theorem P near the initial double zero.

On each cell verify a strict interval enclosure of the integral operator for the radial variables. With the cell rescaled to unit length, compute the Taylor series of the radial flow and linear transfer at the left endpoint by coefficient recursion. For the radial remainder of order $`n`$ repeat at an arbitrary point of the verified tube, using its coefficient of degree $`n`$. For the transfer of order $`m`$, check the infinity norm of the scaled generator is below $`1/2`$ on the tube. The unknown transfer to any intermediate point then has norm less than two. The order-$`m`$ coefficient at that point from identity, multiplied on the right by this unknown transfer, encloses the required Taylor coefficient. Twice the absolute row sum of the former bounds the error in each entry. The constant input and additive integral need no propagated derivative in the last column. Step proposals can be shortened until these tests pass.

Multiply the interval transfers in blocks of at most 64 steps. Impose their two linear matching equations on the two unknown state entries at each end of each block. Add the initial relation and the final value $`\beta(T)`$, and solve with real balls for three right-hand sides giving the constant, initial slack and terminal coefficient. The dependence of $`\beta(T)`$ on the initial $`\beta`$ when the initial slope is set by $`q`$ is strictly positive by the full transfer product over the entire interval of $`q`$. Thus these systems are nonsingular. For fixed slack and terminal value, every component and the final integral are linear fractional functions of $`q`$ since only one row changes. The same holds for the coefficients of the affine solution. Enclosures at both endpoints therefore suffice. The integral follows by summing the fourth-row increments over the blocks. The default orders are $`(n,m)=(38,18)`$ with $`T=24`$, giving $`0.05\pm0.00421`$ for the absolute derivative rounded outward. A separate check uses $`(42,21)`$, proposed step lengths reduced by a factor of $`4/5`$ and $`T=25`$, giving $`0.05\pm0.00329`$. This proves (AR1) with the two omitted tails included. $`\square`$
