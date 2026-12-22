# Can an escaping triangle keep a fixed gap mode?

Assume the [escape paper](../Escape.pdf), Theorem 1: positive masses and
gravity, a centered ordinary motion on an open interval containing a future
ray, and a noncollinear, nonequilateral limiting velocity triangle. Two
limiting speeds of separation may coincide. Write the two successive gaps
as a column $(B-A,C-B)$ with second derivative given by a real $2\times2$
matrix $K(t)$ acting on that column.

For **any** nonempty open window in the interval the following are equivalent:

1. The matrices share one real eigenline throughout the window.
2. Every two of them in the window commute.
3. One fixed pair of side lengths agrees on the **whole** interval.
4. The paper's [one-state test](../proof/IsoCartesianLaunch.lean) succeeds
   for some base at any one chosen date, even outside the window.
5. One real basis diagonalizes all the matrices in the window.

Otherwise, prescribe **two** nonempty open windows, even disjoint ones.
There are dates $s,t$, one in each, with $\det[K(s),K(t)]>0$.
You can even fix $s$ in advance if its triangle is nonequilateral.
More generally, `compare_iff` says that a comparison triangle, on or
off the orbit, commutes with an entire window exactly when it is
equilateral. These are second-order gap matrices; the first-order
evolution is a different matrix problem.

The exception can occur. Take an equilateral initial triangle and
prescribe a scalene noncollinear limiting triangle in
[Maderna–Venturelli, Theorem 1.1](https://doi.org/10.4007/annals.2020.192.2.5).
In the center-of-mass frame this gives a scalene escape with a scalar
matrix at launch. This existence observation is on paper only; the
Lean results use just the motion assumptions above.

## Proof

* [GapMatrix](GapMatrix.lean) checks both acceleration rows. Write
  $a,b,c$ for the inverse cubes of AB, BC, AC and $d=(a-c,b-c)$.
  The determinant of the commutator is
  $G^4 m_1 m_2 m_3 (m_1+m_2+m_3)\det(d(s),d(t))^2$.
  A common eigenvector is killed by the commutator. The factorization
  shows that here a singular commutator is zero.
* [GapWindows](GapWindows.lean) clears the denominators of a linear
  constraint on $d$. The result is a nonzero side polynomial unless
  both coefficients vanish. [Trace.exact_ideal](../proof/TraceCore.lean)
  transfers it from a short interval to the whole motion. Thus when
  there is no side polynomial, the contrasts in each window span the
  plane. No division by a side difference is needed.
* [GapEscape](GapEscape.lean) uses [CycleShape](../proof/CycleShapeFinal.lean)
  to find a triangle. Without a persistent tie, a side polynomial
  would force [algebraic velocities](../proof/VelocityGapFinal.lean),
  contradicting [CycleHeight.free](../proof/CycleHeightFinal.lean).
  This includes the planar case. Conversely a persistent tie gives an
  explicit common eigenbasis, independent of the separation lengths:

  | Base | First vector | Second vector |
  | --- | --- | --- |
  | AB | $(0,1)$ | $(m_1+m_2,-m_1)$ |
  | BC | $(1,0)$ | $(-m_3,m_2+m_3)$ |
  | AC | $(1,-1)$ | $(m_3,m_1)$ |

  The absolute determinant is the sum of the base masses in each case.

## Check

This is an extension outside the archived checkpoint. From `papers/escape`,
use the [package setup](../README.md) and `lake env bash verify.sh` first.
Use the **New output at** directory printed by that run as `base` below.

```sh
base=/absolute/path/to/the/verified/output
lake env bash modes/check.sh "$base"
```

[GapAudit](GapAudit.lean) checks the conclusions directly in the motion
variables and reports axiom dependencies. The extension builds separately
and does not change the original inventories.
