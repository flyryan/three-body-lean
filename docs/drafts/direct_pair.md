# Two measurements of a direct launch

[Subject index](README.md#starting-velocities-and-first-lineups) · [Reader’s guide](../DirectCollapse.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

A fixed negative energy can give different directly collapsing velocities, even from the same noncollinear triangle. A second starting measurement removes this ambiguity.

**Theorem E.** Fix the noncollinear labelled starting triangle, positive masses, $`G`$ and center velocity. Among all direct collapses, at **any** energy, the pair

```math
                      (E,D),\qquad D=-I'(0)/2
```

determines the velocity and remaining time uniquely. Equivalently one can prescribe just the first two derivatives of the inertia at that triangle, since $`I''=4E+2U`$. The result is conditional on existence. A given pair can have no matching direct trajectory. A test of the full velocity is still necessary to certify actual occurrence.

For $`D\ge0`$ the dilation inverse already gives the only candidate, regardless of energy. For $`D<0`$ and $`E\ge0`$ collapse is impossible by convexity of inertia. The subtle case is **initial expansion at negative energy**. It has a strictly decreasing scalar test with an explicit slope margin. This works even if the graph of energy against time has a stationary point.

## A bracket from the starting measurements

Write $`E=-h<0`$, $`D<0`$, and use the two-edge notation $`H`$, $`W_T(H)`$, $`w(z)=W_1(zH)`$ and $`z=T^{-4/3}`$. Let $`D(T),E(T)`$ be the dilation and energy of the unique direct collapse with remaining time $`T`$. Set

```math
                        b=\tfrac32(\pi\kappa)^{2/3}.
```

For every $`z>0`$ we have $`w(z)\ge b`$. In fact, replacing the motion by its mass radius $`r`$ decreases the kinetic energy to $`\dot r^2/2`$ or less than the original value, and the potential is at least $`\kappa/r`$. The scalar action in unit time from zero to a free terminal radius has minimum $`b`$. The expanding radial solution coming to rest at $`R`$ has time $`\pi R^{3/2}/(2\sqrt{2\kappa})=1`$ and action $`3\kappa/R=b`$. It minimizes by the tangent inequalities for the convex kinetic energy and $`\kappa/r`$. The endpoint terms vanish by zero terminal speed and the estimate $`O(t^{-1/3})o(\sqrt t)`$ at zero. Also $`w(0+)\le2^{2/3} b`$. Use two such half-duration radial arcs on an equilateral shape, one reversed, ending at zero. Each costs $`2^{-1/3}b`$. To approximate the desired endpoint, add $`t\sqrt z X_T`$ in mass coordinates with the equilateral factor chosen by polar decomposition as for the trial to a singular endpoint. Every gap is at least its old value and the kinetic integral converges to the old one. By convexity, wherever $`w'(z)\le0`$, $`w(z)\le w(0+)`$.

At a match, $`D(T)=2z^{3/4}w'(z)<0`$ and $`W_T=2D+3hT`$. Thus

```math
               b\le g(T)=\frac{2D+3hT}{T^{1/3}}\le 2^{2/3}b.
```

Since $`g`$ increases strictly from $`-\infty`$ to $`+\infty`$, find any rational $`T_0>0`$ satisfying

```math
                 27\kappa^2<\frac{(2D+3hT_0)^3}{T_0}<33\kappa^2 .
 \tag{E1}
```

Only strict arithmetic comparisons are needed. Using $`b^3=27\pi^2\kappa^2/8`$ and $`3.14<\pi<22/7`$ gives $`g(T_0)<b`$. With $`\rho=64/27`$, $`g(\rho T_0)>\rho^{2/3}g(T_0)>2^{2/3}b`$. Every match therefore has $`T=T_0 u^3`$, $`1<u<4/3`$.

## A monotone inverse including the expanding branch

On this bracket evaluate the computable function

```math
 R(u)=\frac{(3+u^4)[D(T)-D]-6T[E(T)+h]}{2u},
 \qquad T=T_0 u^3 .
 \tag{E2}
```

Every match is a zero. To see why the converse requires checking, this is just one linear combination of two discrepancies. Its usefulness is that it has at most one zero.

Put $`z_0=T_0^{-4/3}`$, $`z=z_0 u^{-4}`$. Then

```math
 R(u)= T_0^{1/3}\{w(z)+(z_0-z)w'(z)\}
             -D\frac{3+u^4}{2u}-3hT_0 u^2 .
```

The expression in braces is the tangent line at $`z`$ evaluated at $`z_0`$. For convex $`w`$ it is nondecreasing in $`z\le z_0`$, hence nonincreasing in $`u`$. The derivative of the other terms is

```math
       \tfrac32 |D|(u^2-u^{-2})-6hT_0u < -3hT_0
```

since $`|D|<3hT_0/2`$ by (E1) and $`1\le u\le4/3`$. Thus $`R(u)-R(v)\ge3hT_0(v-u)`$ whenever $`u<v`$. This proves the uniqueness claim without any second derivative assumption. $`\square`$

At a prescribed rational $`u`$, if $`R(u)`$ is enclosed in $`[l,r]`$, every possible matching $`u_*`$ satisfies

```math
 u+\min(0,l)/(3hT_0)\ \le u_*\le\
 u+\max(0,r)/(3hT_0).
 \tag{E3}
```

One can use this directly even when the sign is unknown. For a total candidate function in this sign sector, clip the inverse to the nearer endpoint in the monotonic sense, choosing $`1`$ if $`R(1)\le0`$ or $`4/3`$ if $`R(4/3)\ge0`$. The same bounds with intersection or clipping give a computable selector. Test the resulting direct velocity against the supplied velocity, including the center motion. Equality is necessary and sufficient for direct collapse. A strict mismatch excludes the whole direct branch. This yields a single computable comparison for the expanding negative-energy case without an exhaustive search over durations. In particular no oracle deciding equality of arbitrary input reals is used to compute the **candidate**. Testing equality itself is a separate matter.

The implementation (`expanding_inverse.py`) checks (E1), rational interval versions of (E2)–(E3) and the whole resulting interval of velocities using the polynomial action inequality. Inputs may be supplied as boxes. In this case the bracket and strict comparison have to hold uniformly, and the result encloses all possible matches in those boxes. A comparison on a box cannot prove that every member collides.
## Analyticity and how many times a negative energy can occur

For fixed positive masses and $`G`$, the direct velocity is real analytic in the nondegenerate endpoint and positive duration. The Hessian of $`W_T`$ with respect to the three Gram entries is positive definite at each such endpoint. These facts strengthen the counting statement. **At fixed negative energy there are only finitely many direct launches.** The number of distinct launches is locally bounded as the terminal triangle and the prescribed strictly negative energy vary. We obtain no bound of two from this argument.

Here is the regularity proof. Use an oriented plane of motion and mass-orthonormal columns, write physical time $`t`$ from ejection, set $`\eta=\log t`$ and $`X=t^{2/3}Z`$. Then

```math
     Z''+\tfrac13 Z'=\tfrac29 Z-ZL(Z),\qquad
              L(Z)=\sum_a c_a b_a b_a^t/|Z b_a|^3 .
```

The direct-tail limit gives convergence of $`Z^tZ`$ to the unique equilateral Gram matrix with $`L=2\mathrm{Id}/9`$, and $`Z'\to0`$. At a representative $`Z_*`$ of this equilibrium the differential of the right side on a matrix $`J`$ has quadratic form

```math
             3\sum_a c_a\frac{\langle Z_* b_a,J b_a\rangle^2}{|Z_* b_a|^5}.
```

It is positive semidefinite with kernel precisely infinitesimal rotation. Indeed the three squared-length variations determine the Gram variation and $`Z_*`$ is invertible.

Impose zero angular momentum and quotient by rotations. The two symmetric matrices $`Z^t Z`$ and $`(Z^t Z)'`$ are analytic local coordinates on this six-dimensional space, since $`Z'=ZP`$ for a unique symmetric $`P`$ obtained by solving the positive Lyapunov equation for the Gram derivative. The orthogonal complement of infinitesimal rotation at the equilibrium represents the three configuration variations. The velocity variations are in that complement by the linearized angular momentum constraint. On each positive Hessian mode of eigenvalue $`\mu`$ the characteristic equation is $`\lambda^2+\lambda/3-\mu=0`$. There are three strictly positive and three strictly negative eigenvalues counting multiplicities.

Consequently the local solutions tending to the equilibrium at $`\eta=-\infty`$ form an analytic three-dimensional manifold of data at a fixed early time. We give the analytic dependence argument to clarify the singular endpoint. Write the reduced equation centered at equilibrium as $`y'=A y+N(y)`$ with $`N=O(|y|^2)`$ analytic. Let $`P_+,P_-`$ be the positive and negative spectral projections of $`A`$, with a local time shift making the early time zero. For small $`\xi\in P_+\mathbb R^6`$ solve on $`s\le0`$

```math
 y(s)= e^{sA}\xi+\int_0^s e^{(s-u)A}P_+N(y(u))\,du
             +\int_{-\infty}^s e^{(s-u)A}P_-N(y(u))\,du .
```

The kernels decay exponentially in their respective integration directions. On a small complex ball this is a contraction both in supremum norm and in $`\sup_{s\le0}e^{-\epsilon s}|y(s)|`$ for $`\epsilon>0`$ smaller than the least positive eigenvalue. This follows by bounding the integral norms by the integrals of the exponential bounds and making the Lipschitz constant of $`N`$ small. Uniform holomorphic iteration gives analytic dependence and exponential decay of the parameter derivatives on smaller balls. Every sufficiently small backward-convergent orbit satisfies the same equation by variation of constants in the negative subspace. This is the local unstable manifold construction. For general context see [Cabré, Fontich and de la Llave](https://web.mat.upc.edu/xavier.cabre/docs/inonres3.pdf).

Lift with an arbitrary rotation at that early time by solving $`Z'=ZP`$. The matrix $`P`$ and its parameter derivatives decay exponentially there. Backward integration therefore keeps the lift and its first parameter derivatives bounded, giving a fourth parameter for the planar rotation. The lift is Newtonian by the zero-spin reduction, or directly by the Riccati equation for $`P`$. In particular all these physical variations $`J=\delta X`$ satisfy $`J=O(t^{2/3})`$, $`\dot J=O(t^{-1/3})`$. The terminal placement depends analytically on these four data by ordinary continuation. A small neighborhood continues through the required compact ordinary segment and keeps full rank.

There is no kernel in the differential to the four terminal coordinates. A kernel variation satisfies $`J(0)=J(T)=0`$ and the Jacobi equation $`\ddot J=\nabla^2 U(X)J`$. Integration by parts is legitimate by the displayed bounds and the inverse-square size of the potential Hessian. Thus

```math
        0=\mathcal Q_X(J)+3\int_0^T
               \sum_a c_a\,\langle X b_a,J b_a\rangle^2/|X b_a|^5\,dt .
```

Both terms are nonnegative. Zero form gives $`\dot J=JP_X`$ on every interior compact interval by the dense-test factorization, where $`\dot X=XP_X`$. This equation extends to the regular end $`T`$ and $`J(T)=0`$ forces the entire variation to vanish. The four chart parameters are independent. The analytic inverse function theorem proves the stated regularity, including dependence on $`T`$ by scaling. For a spatial starting triangle one uses a locally analytic orthonormal frame of its plane.

For a nonzero terminal Gram variation the three squared lengths cannot all have zero variation at the end. On a short terminal interval at least one length therefore varies to first order. The potential remainder in the supporting-plane identity is bounded below there by a positive constant times the square of the perturbation parameter, by strict positivity of the corresponding scalar second derivative. This proves positive definiteness of the Gram Hessian since the action gradient is analytic. In particular the nonnegative dilation and energy inverses are analytic locally even at dilation zero and energy zero, by the strict derivative signs in (3) of the velocity graph.

Finally, $`E(T)`$ is analytic, tends to positive infinity at zero and to zero from below at infinity. A fixed negative level has a compact set of times and a nonconstant analytic function has only finitely many zeros there. Uniformity on nearby data follows from the kinetic and trial bounds for compact time localization in the velocity graph. Around each zero choose a derivative of finite positive order which is nonzero there. That derivative keeps its sign on a small time interval for nearby data and bounds the number of zeros by repeated Rolle. The compact complement is separated from zero. This proves the local bound.

## Checks on an expanding launch

Use $`G=1`$, masses $`(3,4,5)`$ and positions $`(1,3),(-2,-1),(1,-1)`$. At $`E=-8`$ the computational audit (`verify_direct_collapse.py`) first proves separate energy brackets for an inward launch near $`T=1.3871867947`$ and an outward launch near $`T=7.77012504698`$. The second bracket gives $`-21.464582938<D<-21.464582936`$. A fresh call to the monotone selector receives just the triangle, constants, energy and the certified dilation enclosure. It obtains $`T_0=7`$ and returns a time enclosure of width below $`2\times10^{-10}`$ containing the entire outward bracket. The inward velocity is excluded. At $`E=-8,D=-21`$ the selector excludes every direct velocity. This last pair is kinematically feasible. The minimum kinetic energy at that dilation is $`21^2/(2I)`$ with $`I=60`$, strictly below $`U-8`$, and one can add a centered transverse zero-spin component to supply the difference.
