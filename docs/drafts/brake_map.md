# Dropping three bodies from rest

[Subject index](README.md#starting-velocities-and-first-lineups) · [Reader’s guide](../FirstAlignment.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

Three labelled point masses are released from rest. Fix the energy $`-h<0`$, so the initial positive potential is $`h`$. Work modulo translations, rotations and reflection. A syzygy is a line-up. We count first contact at a binary collision, and extend the map by taking the equilateral release to total collision. We keep the **size** of the final configuration. Omitting size would make the proposed inverse impossible on dimensional grounds.

**Theorem D (first arrivals from rest).** For every positive mass triple the map taking a noncollinear release to its first syzygy, with the stated extension, is one-to-one. Its image is an open disk containing the origin and the three entire binary rays in the plane of collinear configurations. The map extends to a proper embedding of the closed shape hemisphere with its three binary points removed. Its three boundary arcs are disjoint real analytic curves of ordinary collinear configurations, strictly inside the Hill region $`U>h`$. In particular its image does not fill the collinear Hill region.

There is a prescription for the boundary using only **collinear releases and their transverse linear equation**. It gives the limit from the noncollinear side. A collinear release itself is collinear at all times. At regular first syzygies in the open image the inverse is real analytic. Each noncollinear configuration in $`U>h`$ also has exactly one arriving brake arc at this energy before first syzygy, when its physical placement is fixed.

These assertions concern the map of [Moeckel, Montgomery and Venturelli, Theorem 1 and Remark on the Range](https://arxiv.org/pdf/1109.1089#page=2), including the boundary extension discussed there. See also their [published article](https://doi.org/10.1007/s00205-012-0502-y). Existence of brake paths filling the Hill region is known more generally from [Montgomery](https://doi.org/10.1134/S1560354723520027). [Link et al.](https://arxiv.org/abs/2611.41774) prove the inertia and side-ordering conjectures for drops. The role of the action comparison here is to obtain uniqueness, the inverse and a description of the whole image. The statements are presented for review.

## Fixed duration with a free starting position

Use mass-orthonormal centered matrices $`X`$ as in the collision comparison, so that

```math
 U=\sum_a c_a/|X b_a|,\quad L=\sum_a c_a b_a b_a^t/|X b_a|^3,
 \quad \ddot X=-XL,\quad K=\tfrac12\|\dot X\|_F^2 .
```

For terminal placement $`Q`$ and duration $`T>0`$ let

```math
 B(T,Q)=\min_{X(T)=Q}\int_0^T(K+U)\,dt .
```

There is no initial constraint. All collision endpoints are permitted. An isometry $`O`$ with $`O^tQ`$ positive semidefinite gives the trial $`Q+(T-t)^{2/3}O`$. Each gap is at least $`(T-t)^{2/3}|b_a|`$. Thus

```math
        0 < B(T,Q)\le C T^{1/3},\qquad
        C=\tfrac23\|O\|_F^2+3\sum_a c_a/|b_a| .
 \tag{D1}
```

The direct method applies because one endpoint is fixed. Marchal's theorem excludes interior collisions. There cannot be an initial collision either. If there were one, deleting the first $`\epsilon`$ of time saves more than any fixed multiple of $`\epsilon`$ for small enough $`\epsilon`$, since $`U\to\infty`$. Stretching the remainder back to duration $`T`$ increases the action by at most $`O(\epsilon)`$. At the regular free end, the first variation gives $`\dot X(0)=0`$. By reflection at any interior syzygy and smoothness of the resulting minimizer, either the whole arc is on a fixed line or it is noncollinear on the open interval. This reflection changes a free start and preserves the prescribed end. If the start is collinear, stationarity at release keeps the whole motion on that line.

For such a brake solution define

```math
 \mathcal Q_X(Z)=\int_0^T(\|\dot Z\|_F^2-\mathop{\mathrm{tr}}\nolimits(Z L Z^t))\,dt
 \quad\text{on } H^1,\qquad Z(T)=0 .
```

Take first tests vanishing near $`T`$, unrestricted at zero. On any noncollinear brake arc before or up to its first syzygy the Riccati factorization gives $`\mathcal Q_X=\int\|\dot Z-ZP\|_F^2`$ with no boundary term because $`P(0)=0`$. The same applies up to a first total collision. Finite action there follows by time reversal of the convex inertia argument, and at a binary by the inner and outer momentum estimates. For a wholly collinear minimizer $`\mathcal Q_X\ge0`$ by the perpendicular second variation. By density the resulting positivity holds on the stated space, using $`Z\mapsto ZL^{1/2}`$ as a contraction in derivative norm exactly as for the two-end comparison.

For every brake solution with this positivity, including any collinear one passing the test, free-start comparison with $`Y(T)=Q`$ gives

```math
        \mathcal A(Y)-\mathcal A(X)\ \ge\ \tfrac12\mathcal Q_X(Y-X)\ge0 .
 \tag{D2}
```

Indeed the tangent inequality for $`U`$ in squared distances gives the first bound after polarization, since the mixed term vanishes by Newton's equation and zero initial velocity. Pass from the indicated dense tests using $`\int\mathop{\mathrm{tr}}\nolimits(XLX^t)=\int U`$. Equality forces the same Gram path by strict convexity in all squared lengths. The initial configurations are then congruent and both have zero velocity, so the whole paths agree up to one constant orthogonal alignment. In particular all minimizers are congruent, even at a singular terminal point. For $`Q=0`$ the equilateral homothetic drop of the prescribed duration is a minimizer by (D2), hence is the only possibility up to congruence.

## The clock and the energy are interchangeable

Denote the initial potential of the minimizer by $`u(T,Q)`$. Its energy is $`-u(T,Q)`$ and $`K+U=u(T,Q)+2K`$. At any different duration $`S>0`$,

```math
               B(S,Q) < B(T,Q)+(S-T)u(T,Q).
 \tag{D3}
```

For $`S<T`$ delete the first $`T-S`$ time units. The deleted kinetic integral is positive, since the initial force is nonzero by homogeneity. For $`S>T`$ prepend waiting at the initial point. Waiting gives the right side and cannot minimize, since it violates Newton's equation on an ordinary interval. Thus $`B`$ is strictly concave in $`T`$ and $`u`$ strictly decreases.

The value and the minimizing paths modulo congruence vary continuously with $`T>0,Q`$. To see this even at a terminal collision, use (D1), compactness after time rescaling, and lower semicontinuity. For the matching upper bound compress a minimizing path slightly and add a connector to the nearby endpoint of mass distance $`\delta`$, with duration $`\delta^{3/2}`$ and action $`O(\sqrt\delta)`$. Such a connector was proved by the Gaussian chord argument in the first equator map. The same estimate holds in every physical dimension at least two. Every subsequential limit minimizes, proving the assertion. The regular initial shape then gives continuity of $`u`$. In particular $`B_T=u`$ by (D3).

At infinity $`u\le B/T\to0`$ by (D1). At zero the initial configuration tends to $`Q`$ by the kinetic bound $`\|X(0)-Q\|_F\le\sqrt{2TB}`$, so $`u\to U(Q)`$, read as infinity at a collision. For each $`Q`$ with $`U(Q)>h`$ there is exactly one duration at which $`u=h`$. It maximizes $`B(T,Q)-hT`$. Conversely, *every* noncollinear drop from potential $`h`$ up to and including its first contact is such a minimizer for its endpoint by (D2). This proves uniqueness for the two arrival problems. For a noncollinear terminal placement the orthogonal alignment fixes the plane pointwise.

The maximum has the interpretation

```math
   \max_{T>0}\{B(T,Q)-hT\}
       =\mathop{\mathrm{dist}}\nolimits_{\rm JM}(\{U=h\},Q)
 \tag{D4}
```

for the length element $`\sqrt{2(U-h)}\,d\ell`$ in $`U\ge h`$, with mass arclength $`d\ell`$. To check the lower bound for a competitor, first parametrize a finite-duration path from the Hill boundary to $`Q`$ and integrate $`K+U-h`$. If shorter than the maximizing $`T`$, prepend zero-cost waiting on the boundary. If longer, discard the beginning, retaining the last $`T`$ and using nonnegativity of the integrand. Either way the result bounds $`B(T,Q)-hT`$ from above. For a rectifiable curve of finite Jacobi length parametrize by $`dt=d\ell/\sqrt{2(U-h+\epsilon)}`$ and send $`\epsilon\downarrow0`$. This costs at most its Jacobi length plus $`\sqrt{2\epsilon}`$ times its mass length. Collision points have arclength measure zero and the time change is by a positive density almost everywhere. The attaining brake path has $`K=U-h`$, which gives equality. The proof uses a **maximum** of free-start values. Minimization over arbitrary durations of the unconstrained functional with negative energy shift would give a different problem.

## The first contact map

Fix $`h>0`$. Each labelled noncollinear shape determines exactly one release size by $`U=h`$. The quotient by orthogonal transformations is the open disk of trace-one positive Gram matrices. Include the equilateral point, mapping it to zero. The target plane consists of unnormalized Gram matrices of rank at most one, a cone on a circle. The collision of a given pair is a ray.

Every noncollinear drop has a first contact in finite time. Indeed all its noncollinear prefixes minimize and

```math
                    hT\le B(T,Q)\le C T^{1/3}.
 \tag{D5}
```

This bounds the prefix duration by $`(C/h)^{3/2}`$. If ordinary continuation fails first, the uniform kinetic integral bound gives a limiting configuration by Cauchy–Schwarz. That configuration is singular. By (D2), a first total collision requires the equilateral release. Every binary terminal placement is actually reached. If its minimizer were collinear, the third body would be exterior to the colliding pair near the end and throughout the collision-free open interval. In Jacobi vectors $`x`$ for the inner pair and $`y`$ for the outer displacement, turn $`x`$ slightly by a constant angle while keeping $`y`$ fixed. The kinetic action is unchanged and $`x(T)=0`$ preserves the endpoint. The two outer squared distances are affine in the cosine of the angle with opposite slopes, and their mass-weighted sum is independent of the angle. At the collinear configuration the nearer member gets farther and the farther member gets nearer for a small turn. Choose the angle uniformly small so their order persists. In fact, with $`p=m_1+m_2`$ and the member nearer the third at offset $`(m_1/p)|x|`$ from the pair center, $`|y|\ge(m_1/p)|x|`$. The squared gap difference after turning is $`2|x||y|\cos\theta+(m_2-m_1)|x|^2/p`$, positive for $`\cos\theta`$ sufficiently close to one. Strict convexity of the inverse square root decreases the potential at every ordinary time. This contradicts minimality. Hence the least-action brake path to a binary is noncollinear before arrival.

Injectivity follows from (D2)–(D3). For continuity, take a converging sequence of ordinary noncollinear releases, allowing an equilateral limit. Durations are bounded above by (D5) and away from zero by ordinary continuous dependence at release. The kinetic integral bound keeps endpoints bounded. Every converging subsequence of durations and endpoints gives, by compactness and continuity of the minimum, a limiting minimizing path from the limiting release. It is noncollinear on the open interval and collision-free there. It must end at the first contact by uniqueness of the initial value problem. This proves continuity, including at binaries and total collision. Invariance of domain gives an open image and a continuous inverse.

## Locating the boundary from collinear drops

Start on one of the three distinct collinear orderings at potential $`h`$. Up to the first collision of this drop write $`X`$ in a fixed line. Solve the two by two real matrix equation

```math
              \ddot F=-F L(X),\qquad F(0)=\mathrm{Id},\quad
              \dot F(0)=0 .
 \tag{D6}
```

Thus $`X(t)=X(0)F(t)`$. Stop at the first zero $`t_*`$ of $`\det F`$. We claim that this zero exists **strictly before collision**, is simple and gives the boundary point $`X(t_*)^t X(t_*)`$.

For any ordinary time before that zero (D6) gives a symmetric $`P=F^{-1}\dot F`$, because $`\dot F F^t-F\dot F^t`$ is constant zero. This proves the same form positivity and global minimality (D2) up to that time, even though the actual motion is on a line. If there were no such zero before the first collision, (D5) would bound the whole interval and its kinetic integral. A collision endpoint would exist. The factorization on tests away from the end and density would give (D2) at the collision as well. A collinear minimizer to a binary was just excluded, and one to zero is excluded by the equilateral competitor. The zero thus occurs at an ordinary point. The same density argument still gives minimality up to that zero.

At the zero the matrix has rank one, since $`X`$ is nonzero. A nonzero row combination $`z`$ of $`F`$ vanishing at $`t_*`$ has nonzero derivative there by ordinary uniqueness. Its derivative is perpendicular to the surviving row by the Wronskian identity, so the determinant zero is simple. For nearby noncollinear releases, solve (D6) with their own $`L(X)`$ and the same initial conditions. Up to collision $`\det X=\det X(0)\det F`$ in any fixed plane. The implicit function theorem and strict positivity on compact earlier intervals identify the continued simple zero with their first syzygy. This proves the continuous extension and real analyticity along each boundary arc.

The extended map remains injective. Each boundary trajectory is minimizing up to its zero and no two inequivalent releases with the same potential can minimize to the same endpoint by (D2)–(D3). Each boundary output has $`U>h`$. For example in the fixed line the two exterior bodies accelerate inward strictly, so the velocity at any positive ordinary time before collision is nonzero. The map is proper into the whole collinear plane. Indeed (D1) and (D5) give a uniform displacement bound $`\sqrt{2C}(C/h)`$ up to arrival. A sequence of release shapes approaching a binary point has unbounded release size since $`U=h`$ and the shape potential diverges. Its outputs therefore leave every bounded set. These are the only deleted points of the closed shape disk. By compactness of the disk this continuous proper injection is a homeomorphism onto a closed subset. Its boundary arcs are precisely the added points in the closure of the open image. This proves the claimed description of the range.

## The regular inverse

At an ordinary noncollinear arrival the full matrix $`X`$ is nonsingular in its plane. At a regular first syzygy $`\det X`$ has a simple zero by the Wronskian argument for (D6), so the forward hitting time is locally analytic. To test the inverse, use a variation $`Z`$ of the motion keeping the arrival fixed to first order, after rotating to align if necessary. Use arrival as the time origin and let the release time be $`-T`$. If $`T`$ varies by $`\eta`$, then

```math
 \ddot Z=\nabla^2 U(X)Z,\quad Z(0)=0,\qquad
 \dot Z(-T)=\eta \nabla U(X(-T)),\qquad
 \langle Z(-T),\nabla U(X(-T))\rangle=0 .
```

The last equation is the fixed release potential. Integration by parts gives

```math
 0=\mathcal Q_X(Z)+3\int_{-T}^0\sum_a
       c_a\frac{\langle X b_a,Z b_a\rangle^2}{|X b_a|^5}\,dt .
```

Both terms are nonnegative. Zero form implies $`\dot Z=ZP`$ on all interior compact intervals, by the dense-test factorization and convergence there. Thus $`Z=A X`$ with a constant matrix $`A`$ in the fixed plane. The vanishing squared-length variations force $`A`$ skew by full rank and polarization. At an ordinary endpoint a planar skew matrix annihilating $`X(0)\ne0`$ vanishes. Hence $`Z=0`$ and then $`\eta=0`$ by the nonzero initial force. For noncollinear arrival the dimensions are equal, with free arrival time and release constrained by one equation. At syzygy they are both two after quotienting by rotations and using the hitting time. This proves local analytic invertibility in both cases. Along a collinear boundary arc restrict to longitudinal variations. There $`U`$ is strictly convex on a fixed ordering of the line, and the integrated longitudinal Jacobi equation already forces $`Z=0`$ by its positive kinetic term. The boundary curves are regular. No differentiability at a binary point or at the origin is used for the embedding. $`\square`$
## Checks on the boundary calculation

The matrix computation (`brake_map.py`) takes the initial Gram matrix of the ordinary edges $`q_1-q_0,q_2-q_0`$. Passing from mass-normalized coordinates to edges conjugates (D6). With $`B`$ the two-edge mass metric and $`C=B^{-1}`$ the right factor is now

```math
 L_{\rm edge} C,\qquad L_{\rm edge}=\sum c_i w_i^3\ell_i\ell_i^t,\qquad
 \ell_i\in\{(1,0)^t,(0,1)^t,(1,-1)^t\}.
```

Here $`w_i`$ are reciprocal lengths. If the initial Gram matrix has entries $`(x,y,z)`$, put $`H=\mathop{\mathrm{diag}}\nolimits(x,z-y^2/x)`$ and start $`F`$ at the upper triangular matrix with diagonal one and upper entry $`y/x`$. This fixed left multiplication leaves the determinant unchanged. The evolving Gram matrix is $`F^t H F`$ and

```math
      \dot w_i=-w_i^3(F\ell_i)^t H(\dot F\ell_i).
```

The system is polynomial and applies at rank one. The checks (`verify_brake_map.py`) require strict positivity of the determinant before a bracket with strictly negative derivative and opposite endpoint signs. These checks are in physical time and stop at ordinary points.

Take $`G=1`$, masses $`(3,4,5)`$ at $`(0,0),(1,0),(2/5,\epsilon)`$, and rescale to release potential $`80`$. The table displays rounded values. Each time enclosure has width below $`10^{-20}`$. The final ratio is the signed projection of the second edge on the first divided by the base length.

| Height relative to base | Arrival time | Final ratio |
|--:|--:|--:|
| $`10^{-1}`$ | 0.111530569186701 | 0.035168821219740 |
| $`10^{-3}`$ | 0.110135814525286 | 0.033120155378502 |
| $`10^{-6}`$ | 0.110135669557612 | 0.033119945798176 |
| $`10^{-9}`$ | 0.110135669557467 | 0.033119945797967 |
| $`0`$ (transverse focus) | 0.110135669557467 | 0.033119945797967 |

In these four nonzero cases the difference of arrival times from the exactly flat calculation lies strictly between $`0.13\epsilon^2`$ and $`0.15\epsilon^2`$. For heights $`\pm 10^{-1},\pm 10^{-6}`$ an independent spatial calculation verifies the signs of oriented area on both sides of the predicted event. It uses the full gravitational equations in regularized coordinates without a determinant equation.

There is also a scalar control with no matrix flow integration. For equal unit masses with the third at the midpoint of the unit base, the half separation $`a`$ satisfies $`\ddot a=-5/(4a^2)`$, with $`a_0=1/2`$. The force eigenvalue in the other mode is $`3/a^3`$. Write $`2a=1/(1+s^2)`$ and $`t=(\arctan s+s/(1+s^2))/\sqrt{20}`$. Dividing the transverse displacement by $`2a`$ gives

```math
             (1+s^2)y''+\tfrac{14}5 y=0,\qquad y(0)=1,\quad y'(0)=0 ,
```

now with $`s`$ derivatives. For $`0<s<1`$ the even series alternates with decreasing magnitudes after the first nonconstant term, by the coefficient ratio $`-[j(j-1)+14/5]/[(j+1)(j+2)]`$. Two consecutive sums suffice for each strict comparison. The first transverse zero is enclosed at physical time $`(0.2861312011630112,0.2861312011630114)`$ by both methods. Two zeros for $`0<s<1`$ would contradict the Dirichlet Poincaré inequality between them. The relative size at the focus is approximately $`0.5057473708924`$.
