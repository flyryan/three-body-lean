# Motion between two prescribed shapes and sizes

[Subject index](README.md#starting-velocities-and-first-lineups) · [Reader’s guide](../FirstAlignment.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

<details>
<summary>Definitions and results used below</summary>

* [A · Action, straight paths and the first lineup](collision_minimizers.md)

</details>

In this section a configuration is specified by its **Gram matrix**, including its size. Two given configurations may be rotated or reflected independently. The action is computed in physical space, and no intermediate rotation is free. This distinction permits a boundary value theorem with no assumptions on either endpoint.

**Theorem G.** For any positive masses, any two positive semidefinite two by two Gram matrices and any positive finite duration, there is a unique minimizing Gram path. Its value is strictly convex jointly in the two endpoint matrices. It lifts to a Newtonian motion of zero angular momentum, unique up to one constant orthogonal transformation. The lift is either on one line throughout or noncollinear everywhere in the open interval. If at least one endpoint has rank two, only the latter is possible. Conversely, **every** zero-angular-momentum Newtonian arc of finite action and full column rank on the open interval minimizes for its two endpoint Gram matrices and its time.

Thus for any given ordinary noncollinear initial triangle the terminal Gram matrix and the duration select exactly one velocity reaching that matrix without an intervening syzygy at zero angular momentum. This statement includes arrival at an ordinary collinear configuration, a binary, or total collision. In a longer trajectory the intermediate configurations and times must still be found and the velocities matched. The theorem imposes no restriction on the number of such joins.

## Convexity by using additional spatial coordinates

In the mass-orthonormal coordinates of Theorem A, let $`X(0)^tX(0)=H_0`$, $`X(T)^tX(T)=H_1`$. Minimize in any physical dimension $`d\ge2`$. The endpoint sets are compact. A finite-action trial is available by joining each endpoint to zero. The direct method and Marchal's theorem give an interior Newtonian solution. Its angular momentum vanishes. Indeed allow a time-dependent orthogonal variation $`\exp(\epsilon f(t)A)X(t)`$ with $`A`$ any skew matrix and $`f`$ constant near each end with different constants. Its first variation is the conserved pairing $`\langle\dot X,AX\rangle`$ times the change in $`f`$. The independent rotational freedoms at the ends force this to vanish, even for singular endpoints.

The reflection argument now works at any interior rank loss because it preserves both endpoint Gram matrices. At such a time velocities lie in the line of the bodies, giving a fixed line throughout. Otherwise $`\dot X=XP`$ with $`P`$ symmetric, so the plane of the columns is fixed. Consequently the minimum is independent of the ambient dimension. In the collinear case the Gram path determines the two signed coordinates along a fixed line up to a common sign. The full-rank case uses the unique symmetric solution of $`\dot H=PH+HP`$ as in Theorem A.

Given two minimizing lifts $`X,Y`$ and $`0<\theta<1`$, stack $`\sqrt{1-\theta}\,X`$ above $`\sqrt\theta\,Y`$ as additional spatial rows. The new Gram path is the convex combination. The kinetic terms combine linearly and the potential combines by strict convexity in squared distances. A strict decrease from the weighted mean occurs unless the original Gram paths agree everywhere. Since dimension does not change the minimum, this proves both uniqueness and strict joint convexity.

## Every arc without a line-up minimizes

On the full-rank open interval the Riccati equation for $`P`$ gives

```math
        -\frac{\mathrm{Id}}{T-t}\preceq P(t)\preceq\frac{\mathrm{Id}}{t}.
```

Apply the reciprocal inequality to each scalar quadratic form in a unit vector, forward at negative values and backward at positive values. For any competitor with Gram path $`N`$, on a compact interior interval $`[a,b]`$ complete the square as in the velocity formula. The action difference is at least

```math
        \tfrac12[\mathop{\mathrm{tr}}\nolimits P(N-H)]_a^b ,
```

with the excess equal to the integral of a nonnegative kinetic square and the potential remainder. Near either endpoint choose a **constant** orthogonal alignment of a competitor $`Y`$ with $`X`$ at that endpoint. The alignments may differ because only the Gram boundary expression is being estimated. With $`Z=Y-X`$ and $`u`$ distance in time to the endpoint, $`\|Z\|=o(\sqrt u)`$ by finite kinetic action. Then

```math
 \mathop{\mathrm{tr}}\nolimits P(N-H)=2\langle\dot X,Z\rangle+
                                   \mathop{\mathrm{tr}}\nolimits(P Z^t Z).
```

This tends to zero along a sequence with $`\sqrt u\|\dot X\|\to0`$, which exists at each end. Taking both limits proves the comparison. This proves Theorem G. $`\square`$

The proof works for $`n`$ bodies in dimension at least $`n-1\ge2`$, with Gram matrices of that size. At a time of least interior rank reflect the part of the minimizer before it in the span there. All velocities at that time belong to the span, which remains fixed and of constant rank on the open interval. To see congruence for two equal Gram lifts at lower rank, choose a full row rank representative $`X`$ in that span. The horizontal condition $`\dot X X^t`$ symmetric determines the lift of a differentiable Gram path uniquely up to constant orthogonal transformation. Indeed the relative orthogonal transformation $`O(t)`$ is smooth locally by a right inverse of $`X`$. Its skew rate $`A=O^t\dot O`$ satisfies $`A XX^t+XX^t A=0`$, hence is zero.

## A quantitative comparison on a half-line

Call a curve a *minimizing ray in Gram coordinates* if each finite prefix solves the Gram endpoint problem for its duration. By replacement every subarc then has the same property. When joining paths at a common Gram matrix one aligns entire pieces by constant orthogonal transformations, which preserve their actions. The preceding theorem applies to the whole ray.

**Mixing lemma.** Let $`X,Y`$ be two such rays with the same initial Gram matrix. Suppose that, after a constant orthogonal alignment at infinity,

```math
            \|X(t)-Y(t)\|^2\le C t\log t \qquad(t\ \text{large}).
 \tag{G1}
```

Then they have identical Gram paths. More generally it suffices that
$`\int^\infty dt/(1+\|X-Y\|^2)=\infty`$.

**Proof.** Write $`A=(X+Y)/2`$, $`B=(X-Y)/2`$ and choose an angle $`\phi`$ equal to $`\pi/2`$ up to some $`t_0>0`$ and zero from some $`T>t_0`$ onwards. Compare the two paths to the two stacks

```math
     \begin{pmatrix}A+\cos\phi\, B\\ \sin\phi\, B\end{pmatrix},
       \qquad
     \begin{pmatrix}A-\cos\phi\, B\\ -\sin\phi\, B\end{pmatrix}.
```

Their Gram paths are complementary convex combinations of the original ones with weights $`(1\pm\cos\phi)/2`$. They preserve both endpoint constraints for the two comparisons. Total potential never increases, and on $`[0,t_0]`$ the saving is

```math
    \int_0^{t_0}\left[V(H)+V(N)-2V\big((H+N)/2\big)\right]\,dt ,
```

where $`V`$ denotes potential as a function of the Gram matrix. Direct differentiation shows that the **sum** of the kinetic integrals increases by exactly $`\int\dot\phi^2\|X-Y\|^2/4`$. The angle can decrease at a rate proportional to $`(1+\|X-Y\|^2)^{-1}`$ on $`[t_0,T]`$, normalized to give the required change. The kinetic increase is then at most $`\pi^2/(16\int_{t_0}^T(1+\|X-Y\|^2)^{-1}dt)`$. Send $`T`$ to infinity. Both originals minimize, so strict convexity forces equal Gram paths up to every $`t_0`$. $`\square`$

In particular the logarithmic loss in (G1) is allowed. This matters at a double characteristic root in the parabolic problem.

## Uniform estimates for the rays

A minimizing arc of duration $`L`$ between configurations $`Q_0,Q_1`$ satisfies

```math
    \int_0^L \left(\tfrac12\|\dot X-\bar V\|^2+U(X)\right)\,dt
                           \le C L^{1/3},
       \qquad \bar V=(Q_1-Q_0)/L .
 \tag{G2}
```

Here the two placements can be those of the actual lift. Add $`L^{2/3}[u(1-u)]^{2/3}Z`$ to the affine chord, $`u=t/L`$, with the Gaussian matrix of the connector proof. The expected excess kinetic action is bounded by a constant times $`L^{1/3}`$ since the cross term integrates to zero. The expected potential satisfies the same bound uniformly in the endpoints. This proves (G2).

For a minimizing ray, $`E<0`$ is impossible by $`\int U\ge -EL`$. Applied on $`[0,L]`$ and $`[0,2L]`$, (G2) gives

```math
           |\bar V_L-\bar V_{2L}|\le C' L^{-1/3}.
```

The same bound holds with $`2L`$ replaced by any intermediate duration. Dyadic summation and the energy identity give

```math
               X(t)=tV+O(t^{2/3}),\qquad \|V\|^2=2E .
 \tag{G3}
```

In fact $`\int_0^L K=EL+O(L^{1/3})`$ and the squared mean speed differs from the mean squared speed by $`O(L^{-2/3})`$. All constants in (G2) and the difference estimate depend only on the masses, dimension and $`G`$.

Every such ray also minimizes $`\mathcal A_E`$ between Gram endpoints with duration free. Replace a subarc by a competitor longer by $`\Delta`$, possibly negative. Correct the change in duration by traversing the subsequent segment of original length $`L`$ in $`L-\Delta`$ units of time. Align that segment at its start. The change in $`\mathcal A_E`$ on it is
$`\Delta^2\int K/[L(L-\Delta)]`$, tending to zero by (G2) and energy. Any strict improvement on the subarc would therefore contradict fixed-time minimality on a long prefix. Conversely an action-minimizing ray for the ordinary placement problem need not have zero spin at positive energy. All comparisons with independently free endpoint rotations in this section concern the Gram problem.

## Prescribed energy between any two configurations

**Corollary G.1.** For any two distinct Gram matrices and any $`h\ge0`$ there is exactly one minimizing Gram path with duration free in $`\mathcal A_h`$. Its duration is unique. If either endpoint is noncollinear this is also the only zero-spin energy-$`h`$ arc having no syzygy on its open interval. With either endpoint fixed in physical space and of full column rank, the velocity there is unique. A vanishing or singular other endpoint is allowed. For prescribed nonnegative change of dilation $`\int(2K-U)`$, the same conclusions hold for the fixed-duration minimizers selected by this scalar.

Write $`W_T(H_0,H_1)`$ for the joint value and $`w(z)=W_1(zH_0,zH_1)`$. The positive function $`w`$ is strictly convex. Its derivative exists at every positive $`z`$, even with rank loss in either endpoint. Indeed dilate a minimizing path spatially by $`\sqrt{(z+\epsilon)/z}`$ at fixed time to obtain an upper test with first-order coefficient $`\int(2K-U)/(2z)`$. The two signs and convexity identify the derivative. It is continuous since $`w`$ is convex and differentiable. Scaling gives the two formulas

```math
 \begin{split}
    z&=T^{-4/3},\qquad W_T=T^{1/3}w(z),\\ D(T)&=\int_0^T(2K-U)\,dt=2z^{3/4}w'(z),\\ E(T)&=\tfrac{\sqrt z}{3}(4zw'(z)-w(z)).
 \end{split}
```

Here $`D`$ is the change in outward dilation, equal to the terminal minus the initial $`\langle X,\dot X\rangle`$ when both are ordinary. Only the integral definition is needed. The endpoint sets have positive distance $`\ell`$ from each other, so $`w(z)\ge z\ell^2/2`$. Also $`w(0)`$ is finite and positive, by the two radial trials and the radius bound for the action. Continuity at zero follows from the connector argument.

In fact $`w'(z)<0`$ for sufficiently small $`z>0`$. To see this, stack a minimizing unit-time arc between two zeros with the extra rows $`\sqrt z(1-t)Q_0,\sqrt z\,t Q_1`$ for representatives of the desired endpoints. The kinetic cost is $`O(z)`$ and every gap can only increase. The zero-to-zero arc may be taken as the equilateral homothety that expands, comes to rest and returns, since $`U\ge\kappa/r`$ and the convex radial problem minimizes by its Euler equation. At either end its gaps are $`O(u^{2/3})`$ where $`u`$ is the remaining distance in time to that end. At an end with nonzero prescribed Gram choose one pair with nonzero prescribed gap. For $`0<u<c z^{3/4}`$ with a fixed sufficiently small $`c`$, its new gap is at least twice the old one. This saves at least $`c' z^{1/4}`$ in the potential integral for some $`c'>0`$. The minimum is independent of dimension, so $`w(z)<w(0)`$ near zero. Convexity proves the derivative claim.

The scalar argument of the direct velocity graph now applies. On the positive-derivative interval $`4zw'-w`$ increases strictly to infinity from a negative value. Its product with $`\sqrt z`$ increases strictly wherever the bracket is nonnegative. Also $`2z^{3/4}w'`$ increases strictly from zero to infinity from the unique zero of $`w'`$ onward. Differentiation in duration gives $`\partial_T(W_T+hT)=h-E(T)`$, changing sign exactly once from negative to positive. This proves the assertions by Theorem G.

There is additional convexity in the energy problem. Put $`M_h=\min_T(W_T+hT)`$ and $`H=(H_0,H_1)`$ as a pair. Then

```math
       M_h(H)^4=\inf_{a>0} a\,[W_1(H/a)+h\sqrt a]^4 .
```

The term $`aW_1(H/a)+h a^{3/2}`$ is convex jointly in $`H,a`$ by the perspective construction and $`h\ge0`$. The map $`(u,a)\mapsto a(u/a)^4`$ is convex and increasing in $`u\ge0`$. Composing and minimizing in $`a`$ proves convexity of $`M_h^4`$. At coincident endpoints the infimum is read as zero using short connectors or the constant path at an ordinary point. For a coincident singular pair of endpoints use the affine chord with the Gaussian addition of (G2). Between two different endpoint pairs, each with distinct ends, strict inequality holds for $`h>0`$. For $`h=0`$ it holds for nonproportional pairs. Indeed at optimizing $`a_i`$ the strict inequality comes either from $`H_i/a_i`$ being different or, when $`h>0`$, from different $`a_i`$ in the strictly convex additional term.
