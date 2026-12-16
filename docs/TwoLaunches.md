# Why there are exactly two direct launches

[Project](../README.md) · [Examples](NegativeEnergy.md) · [Fixed-time theorem](DirectCollapse.md) · [Proof index](ProofIndex.md#11-exactly-two-direct-launches)

Fix positive masses, gravity $`G`$, a noncollinear triangle and its center velocity. Prescribe a negative energy $`-H`$ relative to the center. A direct launch ends at triple collision with no earlier alignment. Write $`I_0`$ for the initial moment of inertia about the center of mass, $`R=\sqrt{I_0}`$ and

```math
\begin{gathered}
\kappa=G\sqrt{\frac{(m_1m_2+m_1m_3+m_2m_3)^3}{m_1+m_2+m_3}},\\[5pt]
x=\frac{HR}{\kappa},\qquad P=\frac{\pi\kappa}{\sqrt2\,H^{3/2}}.
\end{gathered}
```

Let $`\theta_*`$ be the unique solution of $`3\sin\theta_*=\theta_*`$ in $`(0,\pi)`$ and $`x_*=(1-\cos\theta_*)/2`$. [Lean proves](../ThreeBody/ShortAngle.lean#L50) existence, uniqueness and $`0.82<x_*<1`$.

**Theorem.** For $`0<x\le x_*`$ there are [exactly two direct launches](../ThreeBody/TwoNegative.lean#L62). One reaches collision before $`P/4`$ and the other after $`3P/4`$. The velocities differ. For $`0<x<1`$ there are [at least two](../ThreeBody/NegativeLaunch.lean#L55). Throughout $`0<x\le1`$, [at most one direct launch](../ThreeBody/TwoNegative.lean#L45) can take $`5P/9`$ or longer.

At $`x=1`$, [every nonequilateral triangle has at least two direct launches](../ThreeBody/StrictSize.lean#L94). The [equilateral case](RadialLaunches.md) has one launch from rest there and an exact count at every other energy.

The proof treats triangles of arbitrary shape and allows their shapes to change. The two time intervals come from comparison with an equilateral motion. Proving uniqueness on the long interval takes a separate argument. We change the positions and the clock together, so that even a path starting at the singularity gives a useful estimate.

## Comparing the size with an equilateral motion

For the proof run time backward from the collision. Use mass-orthonormal coordinates $`X`$, moment of inertia $`I=\|X\|^2`$, dilation $`D=I'/2`$ and positive binding potential $`U`$. The energy is $`e=\|X'\|^2/2-U`$, and $`D'=2e+U`$. At the ordinary endpoint $`D`$ is the inward dilation of the actual launch. The [shape inequality](../ThreeBody/ShapeMinimum.lean) gives $`U\sqrt I\ge\kappa`$.

Put $`\lambda=\sqrt{2H}`$ and $`a=\kappa/\lambda^2`$. The [reference motion](../ThreeBody/KeplerArc.lean) has radius $`r`$, time $`t`$ and radial velocity $`v`$ given by

```math
\begin{gathered}
r=a(1-\cos u),\qquad t=\frac a\lambda(u-\sin u),\\[5pt]
v=\frac{\lambda\sin u}{1-\cos u},\qquad 0 < u<2\pi.
\end{gathered}
```

Its energy is $`-H`$ and it returns to zero at time $`P`$. For any total collision of energy $`e\ge-H`$ consider

```math
J=r I'-(I+r^2)v=r^2\left(\frac{I-r^2}{r}\right)'.
```

At ordinary instants the derivative with respect to elapsed time is

```math
J'=4r(e+H)+2rU+\kappa(I/r^2-3)\ge0.
```

Indeed, putting $`y=\sqrt I/r`$, the last two terms are at least $`\kappa(2/y+y^2-3)\ge0`$. The [Lean calculation](../ThreeBody/KeplerCompare.lean#L79) differentiates with respect to the angle, so there is a further positive factor $`r/\lambda`$.

There are two endpoint issues. First, the [total-collision assumptions](../ThreeBody/TotalApproach.lean#L30) allow isolated binary collisions with continuous size and dilation. The comparison [passes across them](../ThreeBody/ReturnParameter.lean#L22). Second, near total collision, $`I=O(t)`$ and the dilation stays bounded. The estimates $`t\le ur/\lambda`$ and $`rv=a\lambda\sin u`$ give [a nonnegative lower limit for the comparison](../ThreeBody/KeplerEndpoint.lean#L55). Also $`(I-r^2)/r\ge-r`$. Monotonicity now gives

```math
I(t)\ge r(t)^2,\qquad 2r(t)D(t)\ge (I(t)+r(t)^2)v(t).
```

In particular, if $`R\le r(\theta)`$ for $`0<\theta<\pi`$, the duration cannot lie in the open interval $`(t(\theta),P-t(\theta))`$. Inside that interval the reference radius exceeds the prescribed endpoint size. [This exclusion](../ThreeBody/KeplerTimes.lean#L95) allows earlier lineups.

## Existence and the shorter trip

By the [direct-launch theorem](DirectCollapse.md), each duration $`T>0`$ specifies one direct launch. Its energy $`E(T)`$ varies continuously, is positive for short trips and tends to zero for long trips. At $`P/2`$ the reference radius reaches $`\kappa/H`$. If $`x<1`$ this is larger than $`R`$, so the comparison [forces](../ThreeBody/NegativeLaunch.lean#L20) $`E(P/2)<-H`$. Thus the curve takes the target value on each side of $`P/2`$.

When $`x\le x_*`$ the exclusion applies at $`\theta_*`$. As $`t(\theta_*)<P/4`$, every solution lies in one of the two stated time ranges. On the short one, $`3\sin u\ge u`$ by concavity. Hence

```math
D(T)\ge rv=a\lambda\sin u\ge HT.
```

The [fixed-time comparison after scaling](../ThreeBody/ShortBranch.lean#L47) implies that if a direct trip satisfies $`D(T)\ge-E(T)T`$, every shorter direct trip has greater energy. This proves [uniqueness of the early launch](../ThreeBody/EarlyCollapse.lean#L72).

## A bound on two trips with the same energy

Here is the part of the proof that controls the longer trip. Suppose two direct trips of durations $`s<u`$ have the same energy $`b\le0`$. We prove

```math
2(-b)s^2\le3 I_0.
```

For the direct trip of length $`T`$, write $`e=E(T)`$ and $`W(T)=2D(T)-3eT`$. This endpoint formula is the action, by the equation for $`D'`$. Only the endpoint formula is needed.

Choose $`0<c<1`$ and $`h`$ with $`1+h\ge c`$. Multiply the positions by $`q(t)^2`$ and [change the clock](../ThreeBody/ActionClock.lean#L77) according to

```math
\begin{gathered}
q(t)=1+h(1-t/T),\qquad \sigma(t)=\int_0^t q(w)^3\,dw,\\[5pt]
S=\sigma(T)=T+Th(3/2+h+h^2/4).
\end{gathered}
```

The transformed path has the same endpoints. The action density per unit of original time is $`2(qD)'-3eq+2(q')^2 I/q`$. Convexity of $`I(t)-et^2`$ gives the [upper bound](../ThreeBody/TrialBounds.lean#L17) $`I(t)\le m(t)=I_0t/T+et(t-T)`$. The result is the [finite comparison](../ThreeBody/TrialValue.lean#L106)

```math
W(S)-W(T)+e(S-T)
\le h^2\left[\frac{I_0}{cT}+eT\left(1+\frac h4-\frac{1}{3c}\right)\right].
```

**Why the comparison applies.** Let $`A`$ be the symmetric velocity matrix of the actual flight of length $`S`$, and $`D_S`$ its dilation. Write $`A[X]=\langle XA,X\rangle`$. The proof [differentiates](../ThreeBody/TrialComparison.lean#L60)

```math
\begin{split}
&4qD-6e\int_0^t q(w)\,dw+\frac{4(q')^2}{c}\int_0^t m(w)\,dw\\[5pt]
&\quad-3D_S(\sigma)+6E(S)\sigma-q^4 A(\sigma)[X].
\end{split}
```

Its derivative is nonnegative by the tangent inequality for the potential as a function of squared distances, the square $`\|q^4 XA-qX'-2q'X\|^2/q`$ and $`I/q\le m/c`$. The bound $`A(\sigma)\preceq \mathrm{Id}/\sigma`$, the estimate $`\sigma\ge c^3t`$ and $`I(t)/t\to0`$ [control the initial end](../ThreeBody/TrialValue.lean#L58). At $`T`$ the quadratic form is $`D_S(S)`$. Substitution gives the displayed comparison.

Now minimize $`W(T)+bT`$ over $`[s,u]`$. At either endpoint $`E(T)=b`$ by hypothesis. For an interior minimum, applying the comparison to both positive and negative $`h`$ near zero [forces the same equality](../ThreeBody/ActionMinimum.lean#L53), since $`S-T`$ has nonzero linear coefficient. At the minimum the left side of the comparison is therefore nonnegative for every admissible move inside the interval. Take $`h`$ to zero from an allowed side, then $`c`$ up to one. We obtain $`I_0/T+2bT/3\ge0`$. Since $`T\ge s`$, this proves [the bound on two trips](../ThreeBody/LateLaunch.lean#L68).

Finally $`x\le1`$ implies $`R\le 2a`$. A duration of at least $`5P/9`$ has $`\lambda T\ge10\pi a/9>\sqrt{12}\,a`$, which [contradicts the bound](../ThreeBody/TwoNegative.lean#L22) for the shorter of two such trips at $`b=-H`$. This proves uniqueness on the long interval and completes the count.

## Scope

The argument uses finite changes of duration. It requires no derivatives of the family of minimizing trajectories with respect to duration. The [research draft](drafts/negative_count.md) studies additional questions about derivatives, computability and excluding earlier lineups. These are separate from the direct count above.
