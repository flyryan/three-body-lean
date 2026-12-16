# Why repeated collisions force symmetry

[Launch test and examples](Recurrence.md) · [Lean declarations](AuditRecurrence.md) · [Earlier work](#what-lévy-suggested)

One body, A, escapes at least linearly in time. The other two, B and C, stay a bounded distance apart. If B and C collide at arbitrarily late times, [Lean proves that the launch must have an exact symmetry](../ThreeBody/SpaceFlyoutCoulombInitial.lean#L56). The converse holds too. The [launch test](Recurrence.md#what-to-look-for) needs just relative positions, velocities and the two inner masses.

The hard direction is necessity. The escaping body exerts a small torque on the pair. Even when that torque nearly cancels, it can leave enough angular momentum to keep the bodies apart on every late pass. The proof computes how much is left and then handles the cases where all three leading distance estimates vanish.

## What can happen to the pair?

The [classification by the moment of inertia](FinalMotion.md) covers all motions that last forever. The calculation below focuses on a particular departing body.

Take a Newtonian solution in space with positive masses and the [binary continuation used here](Spatial.md). Write $`e`$ for its energy in the center-of-mass frame. Suppose both distances from A eventually exceed $`ct`$ for some $`c>0`$. Set

```math
\begin{gathered} M=m_A+m_B+m_C,\\ \kappa=G(m_B+m_C),\\ \mu=\frac{m_A(m_B+m_C)}{M},\\ x=C-B,\quad r=\lVert x\rVert,\\ Y=A-\frac{m_B B+m_C C}{m_B+m_C}. \end{gathered}
```

The [outer velocity](../ThreeBody/SpaceFlyoutCoulombThreeWays.lean#L51) $`Y'`$ and $`Y/t`$ have the same limit $`W`$. The [three alternatives](../ThreeBody/SpaceFlyoutCoulombThreeWays.lean#L67) exhaust this escape regime.

| Compare the energies | Behavior of the pair |
|---|---|
| $`2e<\mu\lVert W\rVert^2`$ | $`r`$ stays bounded at late times. |
| $`2e=\mu\lVert W\rVert^2`$ | $`x'`$ and $`x/t`$ tend to zero, with $`r^3/t^2\to9\kappa/2`$. |
| $`2e>\mu\lVert W\rVert^2`$ | $`x'`$ and $`x/t`$ tend to the same nonzero vector. |

Only the first row allows arbitrarily late collisions. In fact, [coming back within one fixed distance at arbitrarily late times](../ThreeBody/SpaceFlyoutCoulombInfinite.lean#L28) suffices to put the pair in that row. From here on assume the first row, so $`W\ne0`$.

## How close are the near misses?

The specific angular momentum $`J=x\times x'`$ extends by zero at a collision. It has a limit. A nonzero limit gives a [positive lower bound on late distances](Radial.md#the-two-cases). If the limit is zero, the pair approaches a repeating radial motion with unit direction $`d`$ and semimajor axis $`a`$. The direction points from B towards C in the limiting motion. In the [Lean construction](../ThreeBody/SpaceFlyoutCoulombFrame.lean#L40), $`a=\kappa/\ell^2`$.

Use the [logarithmic correction to the outer position](../ThreeBody/SpaceFlyoutCoulombIntercept.lean#L55)

```math
\begin{gathered} q=\frac{GM}{\lVert W\rVert^3},\quad \tau=t+q\log t,\\ Y-\tau W\longrightarrow B_0. \end{gathered}
```

The vector $`B_0`$ records the offset of the escaping path. It depends on the time origin. The correction matters when the first distance estimate vanishes.

### First test · Is the escape oblique?

The [leading term](../ThreeBody/SpatialAverageCoefficient.lean#L24) and the [next term](../ThreeBody/SpaceFlyoutCoulombRadial.lean#L57) in the angular momentum are vectors $`C_2,C_3`$. The first has the simple form

```math
C_2=-\frac{15Gm_Aa^2}{4\lVert W\rVert^5}
     (W\cdot d)(d\times W).
```

[Lean proves](../ThreeBody/SpaceFlyoutCoulombApproach.lean#L38) that $`\tau^2J\to C_2`$ at all late times and $`\tau(\tau^2J-C_2)\to C_3`$ along every approach with $`r\to0`$. An oblique escape has both $`W\cdot d\ne0`$ and $`d\times W\ne0`$. Put $`b=\lVert C_2\rVert^2/(2\kappa)`$ and $`c=C_2\cdot C_3/\kappa`$. At the **actual local minima** of the pair distance,

```math
t^4 r=b+\frac{c-4qb\log t}{t}+o(1/t).
```

The [limit at minima](../ThreeBody/SpaceFlyoutCoulombPeriapsis.lean#L46) comes with an all-time statement. The lower limit of $`t(t^4r-b)+4qb\log t`$ as $`t\to\infty`$ equals $`c`$. So for $`b>0`$ the late minima are positive and eventually lie **below** $`b/t^4`$. [Concrete launches](../ThreeBody/SpaceFlyoutCoulombApplication.lean#L74) realize this effect at each prescribed energy $`e\ge-2/3`$ in the units of [the example](NearMisses.md).

### Second test · Where is the escaping path offset?

For parallel or perpendicular escape, $`C_2=0`$. Then [at the minima and as a lower limit over all times](../ThreeBody/SpaceFlyoutCoulombSixth.lean#L40),

```math
t^6r\longrightarrow \frac{\lVert C_3\rVert^2}{2\kappa}.
```

The [coefficient vanishes](../ThreeBody/SpaceFlyoutCoulombDirection.lean#L25) in just two cases.

* **Parallel.** Both $`W`$ and $`B_0`$ lie on the line spanned by $`d`$.
* **Perpendicular.** $`W\cdot d=0`$ and $`B_0\cdot d+\tfrac78 a(m_C-m_B)/(m_B+m_C)=0`$.

### Third test · Are the masses equal?

In the perpendicular case with the adjusted offset above, [one further term](../ThreeBody/SpaceFlyoutCoulombEighth.lean#L37) gives the limit at minima and the lower limit at all times,

```math
t^8r\longrightarrow \frac{1}{2\kappa}
 \left(\frac{105Gm_Aqa^3}{128\lVert W\rVert^4}
             \frac{m_B-m_C}{m_B+m_C}\right)^2.
```

[Unequal masses still rule out every sufficiently late collision](../ThreeBody/SpaceFlyoutCoulombEighth.lean#L45). These sixth- and eighth-power formulas are conditional. They do not by themselves construct launches with positive coefficients in those two cases.

## Why the symmetry must be exact

Arbitrarily late collisions require a zero limiting angular momentum and zero in each applicable distance test. This leaves either the parallel case or equal masses with both $`W`$ and $`B_0`$ perpendicular to $`d`$. An asymptotically symmetric orbit could in principle have tiny departures from symmetry at every finite time.

1. Measure those departures with the sum of three lengths. They are the angular momentum, the difference of the eccentricity vector from its limit $`-d`$, and the component of $`Y`$ outside the proposed line or plane.
2. [The line estimate](../ThreeBody/SpaceFlyoutCoulombAxial.lean#L71) and [the equal-mass plane estimate](../ThreeBody/SpaceFlyoutCoulombNormal.lean#L75) bound the torque and projected force by this same error with decaying factors. Integrating from infinity bounds the supremum of the error on a sufficiently late interval extending to infinity by a strict fraction of itself. [It must vanish](../ThreeBody/SpaceFlyoutCoulombContraction.lean#L60).
3. [This fixes the line of the pair](../ThreeBody/SpaceFlyoutCoulombRigidity.lean#L53) and puts A on the corresponding line or symmetry plane. [Uniqueness through binary collisions](../ThreeBody/SpaceFlyoutCoulombPattern.lean#L52) lets the symmetry propagate back to launch. Conversely, the symmetric solution keeps its fixed line and [has arbitrarily late contacts](../ThreeBody/SpaceFlyoutCoulombRecurrent.lean#L57).

[Eventually zero angular momentum](../ThreeBody/SpaceFlyoutCoulombRecurrent.lean#L62) is equivalent to recurrence in this regime. Angular momentum merely tending to zero also allows [infinitely many near misses without any contact](Collisions.md).

## What Lévy suggested

In [chapter II of his 1943 thesis](https://www.numdam.org/item/THESE_1943__252__1_0.pdf#page=35), Jacques Lévy studies close approaches at positive total energy. In [§18, printed page 44, footnote 1](https://www.numdam.org/item/THESE_1943__252__1_0.pdf#page=49) he lists rectilinear motion, planar isosceles motion with an axis of symmetry, and isosceles motion with a plane of symmetry. He adds *et peut-être uniquement*, “and perhaps only”, about infinitely many collisions in this discussion. The last two arrangements appear together in the plane branch of the [launch test](Recurrence.md#what-to-look-for).

The theorem here proves that these symmetries exhaust the possibilities **when a body escapes at least linearly and the remaining pair stays bounded**, with no restriction on the sign of the total energy. It does not classify all recurrent collisions in permanently bound systems. Lévy himself discusses [other settings for repeated collisions](https://www.numdam.org/item/THESE_1943__252__1_0.pdf#page=34).

[Chazy, 1922, p. 86](https://www.numdam.org/item/ASENS_1922_3_39__29_0.pdf#page=59) already discussed the fourth-power scale for an instantaneous two-body orbit. Useful points for review are the distinction between that orbit and the actual minima, the two exceptional directions, and the passage from asymptotic to exact symmetry. A Lean check verifies the formal statements. Whether comparable results have appeared elsewhere is a separate historical question.

[Reproduce the proof](Recurrence.md#how-to-reproduce-the-checks) · [Review individual statements](AuditRecurrence.md)
