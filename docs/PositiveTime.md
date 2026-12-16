# How soon could all three bodies meet?

[Starting data](StartingData.md) · [Lean theorem](../ThreeBody/RadialSeriesDates.lean#L44) · [Proof steps](AuditPositiveTime.md) · [Numerical checks](../checks/README.md#checking-the-collapse-time-bounds)

**If the energy is zero or positive, the starting positions and velocities give both an earliest and a latest possible time for a triple collision.** A change of shape delays the meeting past the lower bound. Only an equilateral start can attain the upper bound. In that case the two times agree.

These bounds apply whenever a triple collision happens. The [endpoint test](Endpoint.md) decides whether one occurs at the lower bound. If the motion continues past it, the bodies might still meet later. In three dimensions [one successful forecast](Future.md) can establish a complete future. For negative energy there is a [different time calculation](RadialTime.md).

## What the two times mean

Imagine filming three bodies falling toward each other. Subtract the motion of their center of mass. How much of the velocity is bringing everything straight inward? How much is turning the triangle or changing its shape?

* **Lower bound.** A pure contraction uses the same fraction of every separation per unit time. The fraction can change as the bodies fall. [Equality requires this at every ordinary instant](../ThreeBody/RadialSeriesFastest.lean#L28), including the start. If the velocities fail the test even once, collapse comes strictly later.
* **Upper bound.** For fixed masses and overall size the equilateral shape gives the smallest gravitational binding. [Only the equilateral start can reach this deadline](../ThreeBody/RadialSeriesExtremes.lean#L39). If an equilateral start does collapse, [both bounds give the exact time](../ThreeBody/RadialSeriesExtremes.lean#L51).

These are bounds for every motion satisfying [the stated assumptions](../ThreeBody/TotalApproach.lean#L30). There are three positive masses, positive gravity and three distinct starting positions. The proof uses Newton’s equations whenever the bodies are distinct. Earlier two-body contacts are allowed subject to the stated conditions on the regular pieces of the path and the continuous extensions of energy and momentum. Earlier lineups are allowed too.

## A worked example

Put three unit masses at $`-1,0,1`$ on a line with velocities $`2,0,-2`$. Set $`G=1`$. Symmetry keeps the middle body at rest. If the distance of an outer body from the middle is $`a`$, it feels an inward acceleration of $`1/a^2`$ from the middle body and $`1/(2a)^2`$ from the other end.

The starting size squared is $`I=2`$, the inward rate is $`d=4`$ and the energy is $`e=3/2`$. The first term of the lower estimate gives $`1/3`$. Two terms give $`43/120\approx 0.35833`$. Summing further gives the window below.

| Starting data | Earliest time | Latest time | Independent calculation for an outer body |
| --- | ---: | ---: | ---: |
| $`G=1`$, inward speeds 2 | 0.363459949655 | 0.386130305492 | 0.363459949655 |
| $`G=2/5`$, inward speeds 1 | 0.666666666667 | 0.723728402703 | 0.666666666667 |

Both lines contract without changing proportions. They attain the lower bound and miss the upper one. The table gives rounded numerical values. The [independent calculation](../checks/series/positive_time.py) integrates the outer body’s fall using the elementary expression for radial motion. The general inequalities and the equality conditions are proved in Lean.

## Calculating the interval

Work in the frame of the center of mass. Write $`q_i`$ and $`v_i`$ for the initial positions and velocities in this frame. Use [the same quantities as the time test in Lean](../ThreeBody/PhysicalData.lean#L43).

```math
\begin{aligned}
I&=\sum_i m_i\|q_i\|^2,\\[5pt]
d&=-\sum_i m_i\langle q_i,v_i\rangle,\\[5pt]
e&=\frac12\sum_i m_i\|v_i\|^2-G\sum_{i < j}\frac{m_i m_j}{\|q_i-q_j\|},\\[5pt]
\kappa&=G\sqrt{\frac{(m_1m_2+m_2m_3+m_3m_1)^3}{m_1+m_2+m_3}} .
\end{aligned}
```

Here $`I`$ measures the spread of the bodies and $`d`$ is minus half its rate of change. A collapse at $`e\ge 0`$ requires $`d>0`$ and the following [inequality](../ThreeBody/RadialSeriesDates.lean#L35).

```math
k_0=\frac{d^2-2eI}{2\sqrt I}\ \ge\ \kappa.
```

For either choice of $`k`$, compute the three numbers below.

```math
\begin{gathered}
w=\sqrt{2eI+2k\sqrt I},\\[5pt]
S=\frac Iw,\qquad \beta=\frac{2eI}{w^2}\in[0,1).
\end{gathered}
```

The [time function](../ThreeBody/RadialSeriesTime.lean#L20) uses a convergent series of nonnegative terms. The left side uses the actual inward speed, since $`w=d`$ when $`k=k_0`$. The right side needs only the energy, size, masses and gravity.

```math
\begin{gathered}
D(e,k,I)=S\sum_{j=0}^{\infty}\frac{2\beta^j}{(2j+1)(2j+3)},\\[5pt]
\boxed{D(e,k_0,I)\ \le\ T\ \le\ D(e,\kappa,I)} .
\end{gathered}
```

After $`n`$ terms, the [remaining error](../ThreeBody/RadialSeriesInput.lean#L30) is at most $`S\beta^n/(2n+1)`$. The estimate follows by replacing every remaining power by $`\beta^n`$ and summing the differences $`1/(2j+1)-1/(2j+3)`$. When $`\beta`$ is close to one, the interval may narrow slowly.

At zero energy the first term gives [both endpoints exactly](../ThreeBody/RadialSeriesImprovement.lean#L48). At positive energy [both simple bounds are strict](../ThreeBody/RadialSeriesImprovement.lean#L38).

```math
\frac{2I}{3d} \le T \le \frac{2I^{3/4}}{3\sqrt{2\kappa}}.
```

## Why this works

At each ordinary time put $`R=I'/2`$ and $`K=\sum_i m_i\|v_i\|^2`$. The same formula for $`k_0`$ now gives a quantity $`k(t)`$ depending on the current state. Newton’s equations give the [derivative](../ThreeBody/RadialSeriesEffective.lean#L28)

```math
k'(t)=\frac{R\,(I K-R^2)}{2I^{3/2}} .
```

Along a collapse with nonnegative energy, $`R<0`$. Cauchy–Schwarz gives $`I K-R^2\ge 0`$. So $`k(t)`$ [cannot increase](../ThreeBody/RadialSeriesDecrease.lean#L22). The mass and size inequality keeps it [at least as large as](../ThreeBody/RadialSeriesDecrease.lean#L54) $`\kappa`$. This traps the inward speed between the values obtained by holding $`k`$ fixed at $`\kappa`$ and at $`k_0`$.

The proof compares **finite sums** along the path. With $`k=k_0`$, elapsed time plus the lower sum cannot decrease. With $`k=\kappa`$, elapsed time plus the upper sum cannot increase. [Both comparisons](../ThreeBody/RadialSeriesFinite.lean#L18) extend across the allowed binary contacts. Both sums vanish at zero size. Taking their limits gives [the interval for the remaining time](../ThreeBody/RadialSeriesWindow.lean#L20), including when we start the clock partway through the motion.

Equality at the lower end forces [a constant value of the coefficient](../ThreeBody/RadialSeriesCriterion.lean#L36). Equality in Cauchy–Schwarz then forces all the relative velocities to point straight inward at the same fractional rate. At the upper end, equality forces [the initial coefficient to equal the mass bound](../ThreeBody/RadialSeriesLatest.lean#L40). The [equality condition for the shape](../ThreeBody/RadialSeriesExtremes.lean#L20) then requires an equilateral triangle.
