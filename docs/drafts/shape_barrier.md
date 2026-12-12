# Excluding an earlier lineup

[Subject index](README.md#starting-velocities-and-first-lineups) · [Reader’s guide](../FirstAlignment.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

<details>
<summary>Definitions and results used below</summary>

* [S · Isolating possible launches](launch_atlas.md)

</details>

An incoming orbit can pass through line-ups, or even regularized binary encounters, before its last noncollinear segment. This section gives an explicit test that excludes all such histories at once. It also gives a uniform way of finding the last segment when the test at the starting point is inconclusive.

## The cost of changing shape

Remove center motion and use mass-orthonormal columns $`X`$, with $`r=\sqrt I=\|X\|_F`$, $`Y=X/r`$, normalized potential $`\mathcal U(Y)=rU(X)`$ and normalized unsigned area $`\sigma=\sqrt{\det(Y^tY)}`$. Thus $`0\le\sigma\le1/2`$. Write $`M=\sum m_i`$, $`W=\sum_{i<j}m_i m_j`$. By Jensen's inequality,

```math
 \mathcal U\ge\kappa=G\sqrt{W^3/M}
```

with equality exactly at equilateral shapes. Set $`dt=r^{3/2}d\tau`$, $`v=\sqrt r\,\dot r`$, $`w=Y'`$, where the prime denotes the new time and the dot physical time. Define

```math
        d=\frac{v^2}{2}-Er=\frac{(I'/2)^2_{\rm phys}}{2r}-Er
          =\mathcal U-\frac{\|w\|^2}{2} .
```

Here $`(I'/2)_{\rm phys}`$ means $`\dot I/2`$. Energy and the virial identity $`\ddot I=4E+2U`$ give

```math
 r'=rv,\qquad v'=Er+\tfrac12\|w\|^2,\qquad d'=v\|w\|^2/2 .
```

These identities refer to ordinary times. Across an isolated regularized binary the dilation $`\dot I/2`$ and hence $`d`$ extend continuously. Indeed the singular relative momentum is multiplied by a vanishing gap. In a regularizing variable they extend analytically. The kinetic singularity is integrable and all the integrated comparisons below extend across such points.

Read a total collision in the **outgoing** direction. Assume a noncollinear endpoint and $`E\ge0`$. Then the motion leaves the equilateral shape in the limiting sense, $`d\to\kappa`$ at zero, and $`v>0`$ throughout, by strict convexity of $`I`$. The equilateral limit follows from the direct-tail theorem. In particular the starting singularity cannot be Eulerian for a noncollinear trajectory. The basic inequality, written with its full energy factor, is

```math
 (\sqrt d)'=\frac12\sqrt{1+Er/d}\sqrt{\mathcal U-d}\,\|w\| .
 \tag{S1}
```

In reversing the direction the left side changes sign. This measures the radial cost of a prescribed length of shape change without needing the collapse time.

Choose $`0<a<\sigma_{\rm eq}`$. Get a lower bound $`L>\kappa`$ on $`\mathcal U`$ for the shell $`\sigma\le a`$. Suppose the terminal data imply $`d\le d_0<L`$ there, for instance by bounding $`d_0`$ by the **terminal** normalized potential. Along the entire arc $`d`$ cannot exceed its terminal bound. A line-up, including a binary, requires travel in the shell from $`a`$ to zero and then from zero up to at least $`\min(a,\sigma_{\rm end})`$. The map $`\sigma`$ is 1-Lipschitz for shape length, by the norm of the cofactor of $`Y`$ in the plane or by the exterior product rule on the unit sphere. Thus a necessary condition for any line-up is

```math
  \sqrt{d_0}-\sqrt\kappa\ \ge\
       \tfrac12\big(a+\min(a,\sigma_{\rm end})\big)\sqrt{L-d_0}.
 \tag{S2}
```

If $`d_0<\kappa`$ there is no such collapse. If $`E<0`$ the same conclusion holds for a collapse on the current monotone inward leg with the right side multiplied by $`\sqrt{1-|E|r_{\rm end}/\kappa}`$ when this is real. This argument does not follow an arbitrary negative-energy orbit through a radial reversal.

The [rational implementation](../../checks/src/shape_barrier.py) proves $`L`$ from one circle. The normalized Gram matrices in mass coordinates have trace one, with disk coordinates $`n=(H_{11}-H_{22},2H_{12})`$ and $`\sigma^2=(1-|n|^2)/4`$. The potential is convex in $`H`$ as a sum of positive inverse square roots of linear forms. Every segment from the equilateral minimizer into the shell meets its inner circle first, where the potential is no greater. Write $`C=LL^t`$ for the Cholesky decomposition of the inverse mass matrix in ordinary edges, using $`L`$ here only for this factor. Each normalized squared gap is a quadratic form of $`H`$ on the corresponding vector $`L^t b_i`$. The circle is covered by four rotations of the rational unit quadrant $`((1-t^2)/(1+t^2),2t/(1+t^2))`$ times its radius. Upper bounds on squared lengths give lower bounds on potential. Refining this partition produces a strict bound above $`\kappa`$.

For masses $`(3,4,5)`$, $`G=1`$, positions $`(1,3),(-2,-1),(1,-1)`$, $`a=1/4`$, 512 arcs give $`L>104.0075`$. With just the terminal normalized potential, the left side of (S2) is below $`0.31935`$, the right above $`0.54371`$. **At every nonnegative energy the direct velocity is the only collapse velocity from this triangle**, with the center velocity fixed. The same holds on an open neighborhood. The verification (`verify_direct_collapse.py`) constructs the $`T=1`$ launch and reflects it in a hyperplane perpendicular to a zero-spin direction orthogonal to the placement. This preserves energy, spin and dilation. The mass-norm velocity change lies strictly between $`7.31\times10^{-24}`$ and $`7.32\times10^{-24}`$. The reflected launch never reaches total collision. This gives an explicit scale at which the distinction between exact and approximate input already matters.

## A uniform reduction to one equality test

For fixed positive masses and $`G`$, choose $`\delta>0`$ so small that

```math
 \kappa+\delta<L,\qquad
 \sqrt{\kappa+\delta}-\sqrt{\kappa}
     < \frac a4\sqrt{L-\kappa-\delta}.
 \tag{S3}
```

For any outgoing collapse prefix ending with $`d<\kappa+\delta`$, (S1) rules out even a first arrival at $`\sigma=a/2`$. In the incoming direction, if a noncollinear orbit at $`E\ge0`$ really collapses, then as soon as $`d<\kappa+\delta`$ its remaining arc is direct and has $`\sigma>a/2`$ everywhere. These conclusions use the assumption of collapse. The inequality alone does not assert that the orbit will collapse.

**Finite reduction.** On a compact set of ordinary noncollinear starting data with nonnegative energy one can choose a single finite time $`S`$ of the bounded all-pairs flow such that at $`S`$ each member satisfies at least one of

```math
                     \dot I>0,\qquad d<\kappa+\delta.
 \tag{S4}
```

Indeed a noncollapsing orbit has unlimited forward physical time. If it never had $`\dot I>0`$, $`r`$ would stay bounded above and $`\ddot I\ge 2\kappa/r`$ would force $`\dot I`$ to become positive. A collapsing orbit satisfies the second test eventually. The disjunction is open in the starting data, even if an encounter occurs exactly at $`S`$. In the edge lift $`\dot I/2=\sum x_i\cdot P_i=\sum u_i\cdot w_i/2`$ in the notation of the all-pairs Hamiltonian. It persists in forward time since $`\dot I`$ increases and $`d`$ decreases while $`\dot I\le0`$. The open cover at positive integer $`S`$ is nested, hence has a finite subcover. On compact positive parameter ranges one can choose a common $`a`$ and a common positive margin in (S3), using the strict gap for the normalized potential and compactness.

For effectively compact inputs the bound can be found by enumerating integers and finite rational box covers with strict interval proofs of (S4), dovetailing time and precision. For example use a compact box of initial placements separated from collinearity and a compact energy range $`[0,H_*]`$, with velocities parametrized by directions on the centered kinetic sphere and magnitude $`\sqrt{2(E+U)}`$. All local Hopf sections, square roots and the flow at fixed transformed time are computable on suitable open charts. The universal series supplies a converging enclosure if a faster proposal fails. Refine the cover also to certify either $`\dot I>0`$, or $`d<\kappa+\delta`$ together with one of $`\sigma< a/2`$, $`\sigma>a/3`$. The overlap is intentional. In the first two exclusion cases reject. In the remaining case compare the entire velocity at $`S`$ with the unique direct velocity of that placement at the conserved energy, keeping the same center motion. Exact equality is necessary and sufficient, by uniqueness of continuation through every intervening binary. The remaining time is the direct time on equality. Strict discrepancies can be detected by increasing precision. The reduction gives neither a practical uniform cost nor a decision procedure for equality of arbitrary computable reals.
