# How the initial gap affects the closest passes

[Planar launches](../ThreeBody/SpatialAverageGaps.lean#L30) · [Spatial launches](../ThreeBody/SpatialAverageGaps.lean#L48) · [The bounds](../ThreeBody/SpatialAverageSeventh.lean#L64) · [Proof index](AuditIntegrals.md)

For the [family of launches with infinitely many near misses](Integrals.md), let $`s`$ be the starting distance between B and C. At a sufficiently late closest pass, their distance is approximately $`D/t^4`$. How much does fixing the masses, total energy and angular momentum tell us about $`D`$?

**There is no positive lower bound from those quantities alone.** We can choose the initial gap small enough to make $`D`$ smaller than any positive number. Every selected launch still has $`D>0`$, and B and C never meet.

## Two different powers

| What changes | What the proof says |
| --- | --- |
| Time advances along one motion | At the local minima, $`t^4 r(t)\to D`$. Twice the elapsed time gives about one sixteenth of the distance late in the motion. |
| We choose a new launch with starting gap $`s`$ | We can keep the masses, energy and angular momentum fixed while bounding $`D`$ above and below by constants times $`s^7`$. The other initial data are chosen again. |

The bounds have room between them. Halving the gap divides both bounds by 128. It need not divide the actual value by 128.

## Precise bounds

Let $`G>0`$ and the masses be positive. Use $`E`$ for the energy in the center-of-mass frame. Define

```math
\begin{gathered}
\kappa=G(m_B+m_C),\qquad \beta=Gm_Bm_C,\\[5pt]
\mu=\frac{m_Bm_C}{m_B+m_C},\qquad \nu=\frac{m_A(m_B+m_C)}{m_A+m_B+m_C}.
\end{gathered}
```

For the [planar family](../ThreeBody/SpatialAverageGaps.lean#L30), choose any signed total angular momentum and any initial gap satisfying

```math
s>0,\qquad 4|E|s\le\beta .
```

For the [spatial family](../ThreeBody/SpatialAverageGaps.lean#L48), prescribe the magnitude $`j>0`$ of total angular momentum and impose the additional bound

```math
s\mu^2\kappa\le j^2.
```

These are sufficient conditions for this construction. The initial distances from A to both members of the pair can exceed any requested lower bound. The position and velocity of A are adjusted as part of the construction.

For each such choice there is a launch with the following [two-sided bound](../ThreeBody/SpatialAverageRange.lean#L30).

```math
K=\frac{(Gm_A)^2}{\kappa}\left(\frac{\nu}{\beta}\right)^3,\qquad
\frac{K s^7}{2000}\le D\le\frac{K s^7}{12}.
```

Lean separately proves that $`D`$ can be made arbitrarily small [in a plane](../ThreeBody/SpatialAverageSmall.lean#L47) or [in space](../ThreeBody/SpatialAverageSmall.lean#L55). The initial speeds are allowed to grow. These estimates give no stability under rounding the tuned velocities.

## Where the seven comes from

Let $`a`$ be the semimajor axis of the limiting radial orbit, $`d`$ its unit direction and $`W`$ the limiting escape velocity relative to the pair. The [angle formula](Torque.md) contains four powers of $`a`$ and six inverse powers of speed. In this family, $`a`$ is comparable to $`s`$ and the squared speed is comparable to $`1/s`$. Multiplication gives seven powers of $`s`$.

For an exact check, set

```math
u=\frac{s}{a},\qquad
v=\frac{\nu\|W\|^2s}{\beta},\qquad
z=\frac{(d\cdot W)\|d\times W\|}{\|W\|^2}.
```

In Lean, $`a=\kappa/\ell^2`$ and $`\beta=\mu\kappa`$, so `innerShare` is $`\mu\ell^2s/\beta=u`$. The [energy estimates](../ThreeBody/SpatialAverageScale.lean#L39) and [direction estimates](../ThreeBody/SpatialAverageShares.lean#L37) give

```math
\frac95\le u\le\frac{11}5,\qquad
\frac{13}{10}\le v\le\frac{27}{10},\qquad
\frac15\le z\le\frac12.
```

[The exact identity](../ThreeBody/SpatialAverageSeventh.lean#L38) is

```math
D=K s^7\,\frac{225 z^2}{32u^4v^3}.
```

[Substitution of the interval endpoints](../ThreeBody/SpatialAverageSeventh.lean#L50) gives the claimed constants. There is no claim that the constants are best possible.

## Reproduction

```sh
lake build ThreeBody.SpatialAverageSmall
lake env leanchecker --fresh ThreeBody.SpatialAverageSmall
```

For a comparison with a concrete launch, see the [unit-speed example](NearMisses.md). Its starting gap and velocity range are specified separately, with tighter bounds tailored to that example.
