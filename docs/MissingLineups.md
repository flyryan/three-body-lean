# Which first lineups are impossible?

[Project](../README.md) · [Reachable lineups](BinaryLineups.md) · [Main inequality](../ThreeBody/UniformExclusion.lean#L24) · [Worked example](../ThreeBody/MissingLine.lean#L87) · [Sources](References.md)

Three equal masses are in a row. The gaps are both 0.9999. The total energy is correct for a fall from rest. The center of mass is stationary, the angular momentum is zero, the system is contracting and the middle body is crossing the line.

**No triangle released from rest at this energy can give this spacing at its first lineup.** Changing the velocities at the lineup cannot help. Even a sequence of such falls with final distances tending to these values is impossible.

Moeckel, Montgomery and Venturelli described numerical evidence of a missing region in their [Remark on the Range](https://arxiv.org/pdf/1109.1089#page=2). Lean checks an explicit region that every release misses. It applies to all positive masses. The bound can be conservative. The [exact cutoff](OneCutoff.md) is where the ray for the chosen proportions meets one of the [three boundary curves](LineupBoundary.md).

## The test

Use the positive magnitude $`U`$ of gravitational potential energy, so total energy is $`K-U=-h`$ with $`h>0`$. The kinetic energy $`K`$ is measured in the center-of-mass frame. Write $`s=(a,b,c)=(r_{12},r_{23},r_{13})`$ for the actual distances at first alignment. Assume all three are positive.

```math
\begin{gathered}
U(s)=G\left(\frac{m_1m_2}{a}+\frac{m_2m_3}{b}+\frac{m_1m_3}{c}\right),\\[5pt]
p=\frac{\min(m_1m_2,m_2m_3,m_1m_3)}{m_1m_2+m_2m_3+m_1m_3}.
\end{gathered}
```

Energy alone requires $`U(s)\ge h`$. A release from rest at the vertices of a noncollinear triangle has to meet the [stronger condition](../ThreeBody/UniformExclusion.lean#L24)

```math
\boxed{U(s)^2\ \ge\ h^2\left(1+\frac{p^3}{96}\right).}
```

The same inequality holds at every limit of attainable first lineups where the three bodies are distinct. The masses and energy stay fixed while taking limits. Two-body collision records fall outside this test. [Every such record is attainable](BinaryLineups.md).

### Reading the rule as a size limit

Choose any order of the bodies and any ratio of the two gaps. Scale the lineup until $`U=h`$. Call that size 100%. At this size the kinetic energy would have to be zero. Now multiply **every** length by $`r`$, leaving the ratios alone. Since $`U`$ becomes $`h/r`$, every attainable fraction and its limits [satisfy this bound](../ThreeBody/UniformExclusion.lean#L36)

```math
r\le \frac{1}{\sqrt{1+p^3/96}}.
```

For equal masses $`p=1/3`$ and the right side is $`\sqrt{2592/2593}`$, about 99.981%. Lean checks [the entire interval](../ThreeBody/UniformExclusion.lean#L64) from exactly 99.981% up to, but excluding, 100%. These sizes allow strictly positive kinetic energy. None can be approached as first lineups of releases at the stated energy.

## The example in numbers

Take $`G=m_1=m_2=m_3=1`$, $`h=5/2`$, $`r=9999/10000`$ and $`u=\sqrt{5/79992}`$. Use the following positions and velocities in two perpendicular unit directions.

| Body | Position | Velocity |
|---|---|---|
| 1 | $`(-r,0)`$ | $`(u,u)`$ |
| 2 | $`(0,0)`$ | $`(0,-2u)`$ |
| 3 | $`(r,0)`$ | $`(-u,u)`$ |

The outer bodies move toward each other and upward. The middle one moves down. The velocities add to zero and their moments cancel. The kinetic energy is $`4u^2=5/19998`$. The gravitational term is $`5/(2r)`$, so the total is exactly $`-5/2`$. Since $`r^2(2593/2592)>1`$, the spacing fails the test. The [formal example](../ThreeBody/MissingLine.lean#L87) checks the energy, angular momentum, contraction, transverse velocity difference and exclusion from the closure of the image.

## Where the bound comes from

A fall from rest has to last a minimum amount of time. It also has to gain a minimum amount of kinetic energy over that time. Combining the two estimates removes the initial triangle from the calculation.

### 1. Even an almost flat triangle takes time to line up

Let $`M=m_1+m_2+m_3`$ and let $`2d`$ be the shortest initial distance. The [time estimate](../ThreeBody/MinimumTime.lean#L18) is

```math
T^2\ge \frac{d^3}{GM}.
```

If the time were shorter, [the acceleration bound](../ThreeBody/NearStart.lean#L60) would keep every body within $`d/2`$ of its starting point. All separations would stay above $`d`$. Now project the motion perpendicular to the final line. If the greatest projected distance from that line during the fall is $`b`$, the projected accelerations are bounded by $`2GMb/d^3`$. Starting from rest, even the body that reaches distance $`b`$ has to cover that distance by the end. [Integrating the speed bound](../ThreeBody/TransverseTime.lean#L59) gives $`b\le GMbT^2/d^3`$. The factor $`b`$ is positive and cancels. This explains why starting almost flat cannot evade the estimate.

### 2. Kinetic energy has a rising lower bound

Put $`A=m_1m_2+m_2m_3+m_1m_3`$ and $`\kappa=GA\sqrt{A/M}`$. Throughout the open interval before the first lineup, Lean proves

```math
U(t)^2 \ge h^2+\frac{h^5t^2}{12\kappa^2}.
```

Since $`K=U-h`$, this gives a [lower bound on kinetic energy](../ThreeBody/UniformGain.lean#L38). The bound increases with time. It leaves open whether the actual kinetic energy increases at every instant.

The proof compares the true fall with an auxiliary curve ending at the observed triangle. At each vertex, take half the sum of the two unit vectors pointing away from the other bodies. Moving all three along these vectors by a parameter $`w\ge0`$ [increases each separation by at least](../ThreeBody/WidenGaps.lean#L24) $`w`$. Each body moves by at most $`w`$.

Here are the details of the comparison. Fix an observation time $`t`$ and write $`b=h/U(t)`$, $`g=h/(GA)`$ and $`W=A/M`$. For $`0\le s\le t`$, choose $`w=\alpha(t^2-s^2)`$. The [three reciprocal-distance estimates](../ThreeBody/WidenEnergy.lean#L55) imply that the positive potential of the auxiliary triangle, multiplied by $`b+gw`$, is at most $`h`$. The [quadratic comparison](../ThreeBody/TrialCurve.lean#L18) then gives a lower bound of $`h(b+gw)^2`$ for the force matrix of the actual trajectory evaluated on this auxiliary triangle in mass coordinates.

The squared speed in those coordinates is at most $`16W\alpha^2s^2`$. The [integrated estimate](../ThreeBody/TrialIntegral.lean#L18) uses the zero initial velocities and the fact that the two triangles agree at $`t`$. Dropping a nonnegative term gives

```math
3hb^2+(4hbg\alpha-16W\alpha^2)t^2\le 3h.
```

Taking $`\alpha=hbg/(8W)`$ [gives the stated inequality](../ThreeBody/TrialEstimate.lean#L44). If all the terminal distances are positive, it extends to the last instant by continuity.

### 3. Only a mass ratio remains

At rest, each positive term of the potential is at most $`h`$. Therefore every initial length is at least $`GpA/h`$. Use $`d=GpA/(2h)`$ in the time estimate. Substitution in the kinetic estimate [cancels the dimensional factors](../ThreeBody/MassMargin.lean#L55). The resulting condition on $`U/h`$ is continuous wherever all distances are positive, which gives the closure statement.

An [independent estimate using the diameter](../ThreeBody/HillClosure.lean#L59) gives a second necessary condition. Neither test on its own decides which of the remaining ordinary lineups occur.
