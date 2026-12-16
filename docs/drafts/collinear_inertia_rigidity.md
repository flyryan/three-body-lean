# Motion that stays on a line

[Subject index](README.md#background-for-the-size-calculations) · [Reader’s guide](../SizeRecords.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

Fix positive masses $`m_1,m_2,m_3`$, gravity $`G>0`$, and energy $`E`$. Use the centered, zero-total-momentum frame, with

```math
I=\sum_i m_i|q_i|^2,\qquad
T=\tfrac12\sum_i m_i|\dot q_i|^2,\qquad
U=G\sum_{i < j}\frac{m_i m_j}{|q_i-q_j|},\qquad E=T-U.
```

The comparison class is the set of collision-free Newtonian solutions whose positions remain collinear on an open interval around the observation time. Physical rotations and permutations of equal masses are allowed when comparing states. In one physical dimension, use line reflection in place of physical rotations. The result concerns a global fiber inside this class of solutions.

**Theorem.** Suppose the reference solution is persistently collinear and changes shape. Any persistently collinear solution with the same masses, energy, and inertia history is obtained from it by a single fixed physical rotation (or line reflection in dimension one) and a permutation of equal masses. More precisely, the jet $`J_7=(I,I',\ldots,I^{(7)})`$ suffices at a time of nonzero shape speed, and $`J_{12}`$ suffices at every collision-free time of the reference solution, including a turning point of the shape. These orders are sufficient bounds.

## Why a changing collinear shape stays on one fixed line

Locally write $`q_i=b_i e`$, where $`e(t)`$ is an analytic unit vector along the line, for example the normalized vector $`q_2-q_1`$. All forces are parallel to $`e`$. Taking the inner product of $`\ddot q_i`$ with $`e'`$ gives

```math
2b_i'|e'|^2+b_i e''\cdot e'=0.
```

In physical dimension at least two, the conserved angular-momentum bivector is $`\mathcal L=I e\wedge e'`$, with norm $`I|e'|`$. If it is nonzero, then $`|e'|'/|e'|=-I'/I`$, so the displayed equation gives $`2b_i'=(I'/I)b_i`$. All $`b_i/\sqrt I`$ are constant and the shape is fixed. A changing collinear shape therefore has $`\mathcal L=0`$, so $`e'=0`$.

## Shape speed and the normalized potential

For a fixed-line solution set $`x_i=\sqrt{m_i}\,b_i`$. These coordinates lie in the Euclidean plane

```math
W=\{x\in\mathbb R^3:\ \textstyle\sum_i\sqrt{m_i}x_i=0\}.
```

Write $`x=\rho u(\theta)`$, where $`\rho=\sqrt I`$ and $`u(\theta)=(\cos\theta,\sin\theta)`$ in an orthonormal basis of $`W`$. If $`\mathbf e_i`$ are the ambient coordinate vectors, define

```math
b_{ij}=\mathbf e_i/\sqrt{m_i}-\mathbf e_j/\sqrt{m_j},\qquad
n_{ij}=b_{ij}/|b_{ij}|,\qquad
A_{ij}=\frac{G(m_i m_j)^{3/2}}{\sqrt{m_i+m_j}}.
```

The vectors $`b_{ij}`$ lie in $`W`$. The three lines $`n_{ij}\cdot u=0`$ are distinct. The normalized potential and kinetic energy are

```math
F(\theta)=\rho U=\sum_{i < j}\frac{A_{ij}}{|n_{ij}\cdot u(\theta)|},\qquad
2T=\rho'^2+\rho^2\theta'^2.
```

The Lagrange–Jacobi identity $`I''=4E+2U`$ gives two quantities directly from the record,

```math
\mu(t)=\tfrac12\rho(t)(I''(t)-4E)=F(\theta(t)),\qquad
D(t)=\frac{I''(t)-2E-\rho'(t)^2}{\rho(t)^2}=\theta'(t)^2.
\tag{1}
```

The angular equation in the mass-weighted plane is

```math
(\rho^2\theta')'=\rho^{-1} F'(\theta).
\tag{2}
```

At a zero of $`\theta'`$, equation (2) gives $`\theta''\ne0`$ unless $`F'(\theta)=0`$. If both $`\theta'`$ and $`F'(\theta)`$ vanish, the radial solution at this fixed angle satisfies the full Newtonian equation through those initial data. Uniqueness then gives a fixed shape. Thus every shape turning point in the theorem is simple as a zero of shape velocity.

On each collision-free arc $`F''(\theta)>0`$. Each term is a positive multiple of a secant with positive cosine, whose second derivative is $`\sec(s)(1+2\tan^2(s))>0`$. It follows that a changing shape always has $`(\mu',\mu'')\ne(0,0)`$. If $`\theta'\ne0`$, then either $`F'\ne0`$ and $`\mu'\ne0`$, or $`F'=0`$ and $`\mu''=F''\theta'^2>0`$. At a turning point, $`\mu''=F'\theta''=\rho^{-3}(F')^2>0`$ by (2). A fixed shape, including a rotating one, has constant $`\mu`$. The fourth inertia jet already excludes every fixed-shape candidate, since it determines both $`\mu'`$ and $`\mu''`$. Consequently every remaining persistently collinear candidate stays on a fixed physical line, without using an angular-momentum measurement.

## Finite order and classification of the resulting symmetry

Put the observation time at zero. For two fixed-line solutions with the same $`J_N`$, equation (1) gives $`\mu_1-\mu_2=O(t^{N-1})`$ and $`D_1-D_2=O(t^{N-1})`$. At nonzero shape speed choose $`\epsilon\in\{-1,1\}`$ with $`\theta_2'(0)=\epsilon\theta_1'(0)`$. Factor the difference of the squared angular velocities and divide by the factor nonzero at zero to get

```math
\theta_2(t)=\theta_2(0)+\epsilon(\theta_1(t)-\theta_1(0))+O(t^N).
\tag{3}
```

At an ordinary turning point, both angular velocities vanish at zero. Equality of the coefficient of $`t^2`$ in $`D`$ shows that the two angular accelerations have equal nonzero magnitude. Choose $`\epsilon`$ to match their signs. The noncanceling factor in the difference of squares now has a simple zero at zero, giving (3) with $`O(t^{N-1})`$.

Write $`s(t)=\theta_1(t)-\theta_1(0)`$, and define the analytic germ

```math
f(s)=F(\theta_1(0)+s)-F(\theta_2(0)+\epsilon s).
```

The estimates show that $`f(s(t))=O(t^{N-1})`$. The key restriction is that a nonzero $`f`$ has order at most five at $`s=0`$. Indeed each of its six terms has the form $`c/(a\cos s+b\sin s)`$ locally, because the denominator has constant nonzero sign there. Multiply by $`\cos s`$, and let $`z=\tan s`$. The result is a sum of at most six reciprocals of affine functions, with constant coefficients. After combining proportional denominators, the common denominator is nonzero at zero, and the numerator has degree at most five. It follows that a nonzero $`f(s(t))`$ has order at most five when shape speed is nonzero, and at most ten at a turning point. With $`N=7`$ and $`N=12`$ respectively, the residual bounds force $`f=0`$.

The map $`u(\theta_1(0)+s)\mapsto u(\theta_2(0)+\epsilon s)`$ extends to an orthogonal transformation $`P`$ of $`W`$. Equality $`f=0`$ identifies the two signed trigonometric rational expressions on their common domain. To see this, clear denominators and apply the real analytic identity theorem to the trigonometric polynomial. Each term has a simple pole at each of the two antipodal unit directions on its collision line. The other two terms are regular there. A unit linear form on $`u(s)`$ has derivative of absolute value one at its zero. Thus the absolute value of each pole residue is the coefficient $`A_{ij}`$. It follows that $`P`$ permutes the collision lines and preserves their corresponding $`A_{ij}`$.

Within the three possible pairs, any two share one mass. The function $`(m_i m_j)^{3/2}/\sqrt{m_i+m_j}`$ is strictly increasing in each mass separately, as is seen by logarithmic differentiation. Two pair coefficients therefore coincide exactly when their nonshared masses are equal. For three distinct masses the induced line permutation is the identity. With exactly two equal masses it is either the identity or the swap induced by exchanging those two labels. With all three equal masses every line permutation is induced by a label permutation. After composing with the corresponding mass-preserving label permutation, $`P`$ fixes all three distinct lines individually. An orthogonal map of a plane that fixes three distinct lines is $`+\mathop{\mathrm{Id}}\nolimits`$ or $`-\mathop{\mathrm{Id}}\nolimits`$. The latter reverses the physical line direction.

At the observation time, $`P`$ relates the two normalized positions and their angular derivatives. Equality of $`I,I'`$ relates their scales and radial velocities. The initial states are therefore related by the claimed fixed physical symmetry and equal-mass relabeling. Uniqueness of the Newtonian equations carries this equality throughout the common collision-free interval.

## Finite reconstruction on the fixed-line class

From $`J_2`$, calculate $`\rho(0),\rho'(0),\mu(0)`$, and $`D(0)`$. Fix the physical line orientation by requiring $`b_2>b_1`$. The resulting semicircle of normalized shapes has three collision-free open arcs. Strict convexity gives at most two roots of $`F(\theta)=\mu(0)`$ in each arc. Each root gives at most two angular velocities from $`\theta'^2=D(0)`$. This procedure produces at most twelve fixed-line phase candidates modulo physical rotations before testing the higher observations. The roots may also be computed in Cartesian unit-circle coordinates by retaining the fixed signs of the three linear forms and clearing their nonzero denominators. For algebraic input data this gives an exact algebraic enumeration.

For each candidate, use the Newtonian equations to compute the derivatives through order seven when $`D(0)>0`$, or through order twelve when $`D(0)=0`$. The theorem leaves exactly one candidate up to equal-mass labels for a changing-shape reference. Since the complete trace determines the same jets, the same reconstruction applies to an exact history.
