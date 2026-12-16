# How far apart can the bodies be at their first lineup?

[Project](../README.md) · [Theorem in Lean](../ThreeBody/OneCutoff.lean#L56) · [Proof index](ProofIndex.md#24-one-size-cutoff-for-each-lineup) · [The boundary curves](LineupBoundary.md)

Imagine a photograph of three bodies on a line. The middle body is halfway between the other two. You know their masses and the total energy. Could this be the first time they lined up after someone let go of all three at rest?

**It depends on the distance between the outer bodies.** For this spacing there is a single cutoff. As you enlarge the photograph, the answer changes from yes to no exactly once. Moving the middle body off center changes the cutoff. The rule still works for every position strictly between the ends and for any three positive masses.

| Distance between the outer bodies | What the photograph tells you |
|---|---|
| Below the cutoff | Exactly one starting triangle works, up to shifting, rotating or reflecting it. |
| At the cutoff | A sequence of increasingly flat triangles gets arbitrarily close. No triangle reaches the record exactly. |
| Above the cutoff | Even approximating the record arbitrarily closely is impossible. |

The cutoff concerns **the first lineup of a triangle released from rest at the chosen energy**. With two bodies at the same position, [every positive distance to the third works](BinaryLineups.md). An equilateral release gives the single point where all three meet. The theorem imposes no restriction on later lineups of the same motion.

## An example with equal masses

Give each body mass 1, take $`G=1`$ and set the total energy to $`-5`$. Put the middle body at the midpoint. If the span is $`r`$, the positive magnitude of the gravitational potential is $`2/r+2/r+1/r=5/r`$. Energy conservation allows spans up to 1.

The [numerical calculation](../checks/research/verify_brake_map.py) puts the first-lineup cutoff near **0.50575**. A span of 0.4 falls below that estimate. A span of 0.6 passes the energy test and falls above the estimated cutoff. This gives a sense of how much information the requirement of a *first* lineup adds.

Lean proves the existence and uniqueness of the cutoff. The decimal comes from two calculations of a transverse zero, one using a matrix and the other an alternating series. These calculations use separate software. The [mass-only inequality](MissingLineups.md#reading-the-rule-as-a-size-limit) gives a rigorous upper bound of about 0.99981 in this example.

The [time and energy theorem](ArrivalTimes.md) answers the corresponding question when the photograph fixes all three distances and the elapsed time is allowed to vary.

## Exact statement

Fix $`G>0`$, three positive masses and total energy $`-h<0`$. Work in a finite-dimensional real inner product space of dimension at least two. Label the bodies and keep all three distances $`s=(r_{12},r_{23},r_{13})`$. Assume each distance is positive and one is the sum of the other two. Write $`P`$ for the set of first-lineup records from noncollinear releases at rest. Include a first binary collision and the equilateral triple collision. Define

```math
U(s)=G\sum_{i < j}\frac{m_i m_j}{r_{ij}},\qquad
p_0=\frac{\min_{i < j}(m_i m_j)}{\sum_{i < j}m_i m_j}.
```

There is [exactly one scale](../ThreeBody/OneCutoff.lean#L56) $`a>0`$ with $`as`$ on the boundary of $`P`$ in the lineup plane. For every $`b\ge 0`$,

```math
\begin{gathered}
bs\in P \iff b < a,\qquad bs\in\overline P \iff b\le a,\\[5pt]
a\le \frac{U(s)}{h\sqrt{1+p_0^3/96}} < \frac{U(s)}h .
\end{gathered}
```

Choosing a unit span for $`s`$ makes $`a`$ the cutoff in units of length. Choosing $`U(s)=h`$ makes it a fraction of the span allowed by energy alone. [The unique release](../ThreeBody/OneCutoff.lean#L74) is a triple of labeled starting distances. [Rigid placement](../ThreeBody/ReleaseCongruence.lean#L70) recovers the corresponding history up to a single isometry.

## Why a curve can cross each direction only once

The [boundary theorem](LineupBoundary.md) gives three curves, one per middle body. A simple curve could turn back and cross the same ray twice. The key step is to prove that moving the middle body along the **starting** line moves it in the same direction, as a fraction of the span, on the **limiting final** line.

The limiting time needs care. An exactly flat start stays flat. Its clock records the limiting time at which nearby, slightly raised triangles first line up. Call this the *focus*. The following steps explain the comparison used in Lean.

### 1. Follow two gaps

Call the masses in order $`\ell,m,n`$ and their sum $`M`$. Write $`r`$ for the span, $`x`$ for the fraction occupied by the left gap and $`b=1-x`$. Primes below use $`d\tau=dt/r^{3/2}`$. Set $`p=x'`$ and $`v=-r'/r`$. The [forces](../ThreeBody/FallForce.lean#L37) give

```math
\begin{aligned}
g&=G(\ell+n+m/x^2+m/b^2),\\[3pt]
W&=G\left(-\frac{\ell+mb}{x^2}+\frac{n+mx}{b^2}+\ell x-nb\right),\\[3pt]
B&=G\left(\frac{\ell+m}{x^3}+\frac{m+n}{b^3}+\ell+n\right)-2g,\\[3pt]
p'&=W+vp/2,\qquad v'=g-v^2/2 .
\end{aligned}
```

The functions $`B`$ and $`W_x=2B+3g`$ are [strictly positive](../ThreeBody/RayGravity.lean#L55). Where $`W>0`$ at release, [the fraction increases strictly](../ThreeBody/RayOrder.lean#L72). Reflection handles $`W<0`$. The [balanced case](../ThreeBody/RayCenter.lean#L29) keeps a constant fraction.

### 2. Match the two falls by their fraction

Consider the increasing branch with $`x_1(0)<x_2(0)`$. Suppose the second reaches its focus at a fraction no greater than the first. Then every fraction in the second fall also appears in the first, after the first has begun to move. [Pair these instants](../ThreeBody/RayMatch.lean#L28).

At the first match the first fall has kinetic energy and the second is at rest. At the same energy and shape this makes $`r_1<r_2`$. The inequality persists. If the spans agreed, all three distances would agree, and [the starting distances would have to agree](../ThreeBody/MarkedFall.lean#L61).

Write $`J=\ell n+\ell m x^2+mn b^2`$, $`A=m(\ell x-nb)`$, $`C=m(\ell+n)`$. The [energy identity](../ThreeBody/FallMetric.lean#L82) and the direction of contraction give

```math
\begin{gathered}
Jv^2-2Avp+Cp^2=2M\big(G(\ell m/x+mn/b+\ell n)-hr\big),\\[5pt]
Jv-Ap\ge 0.
\end{gathered}
```

At a first tie of speeds $`p_1=p_2`$, this would force $`v_1>v_2`$. The derivative of $`p_1^2-p_2^2`$ in the second clock would be positive there. A positive difference cannot first reach zero that way. Thus [the first fall passes each matched fraction faster](../ThreeBody/RaySpeed.lean#L51), including at the last match.

### 3. Keep track of the approach to the focus

The comparison matrix $`R`$ of the [joint equations](../ThreeBody/JointField.lean#L34) is negative semidefinite. Its trace controls every entry. The bodies remain distinct at the focus, so a bounded matrix would allow the joint solution to continue. This would contradict the [maximal time](../ThreeBody/EdgeClock.lean). Hence [the trace tends to minus infinity](../ThreeBody/TracePole.lean#L40).

Put $`k=-r^{3/2}\mathop{\mathrm{tr}}\nolimits R-2v`$. The [trace and determinant calculation](../ThreeBody/FallDeterminant.lean#L66) works even when the area is zero. It gives

```math
\begin{gathered}
k'=k^2+\alpha k+c,\qquad \alpha=v/2+2Ap/J,\\[5pt]
c=B+2Cp^2/J .
\end{gathered}
```

Starting at zero, $`k`$ stays nonnegative and tends to positive infinity at the focus. To compare the falls there, use the [bounded quantities](../ThreeBody/RayFocus.lean) $`Y=1/(1+k)`$ and $`\eta=1-Y`$. Their final values are exactly 0 and 1. Lean [derives all these hypotheses from the physical motion](../ThreeBody/FallFocus.lean#L51).

### 4. Rule out the reversed order

For a single increasing fall define $`H=W\eta-BpY`$. After subtracting a continuous multiple of $`H`$ from $`H'`$, the [remaining term](../ThreeBody/RayLead.lean#L49) is $`p^2 YN/(JW)`$. Its sign follows from [this identity](../ThreeBody/RayIdentity.lean#L20).

```math
\begin{aligned}
N&=J(B^2+BW_x-WB_x)+2ABW+2CW^2\\[3pt]
 &=\frac{6G^2(x^2-x+2)J^2}{x^3(1-x)^3}>0 .
\end{aligned}
```

An integrating factor gives $`H>0`$ after release. For the matched pair let

```math
Z=\eta_1p_2Y_2-p_1Y_1\eta_2 .
```

In the second clock [the same calculation](../ThreeBody/RayCompare.lean#L20) leaves $`(1-(p_2/p_1)^2)H_1Y_2`$ after subtracting a continuous multiple of $`Z`$. This is positive in the open interval. Starting from zero, $`Z`$ must be [strictly positive even at the last match](../ThreeBody/RayCompare.lean#L39). But $`Y_2=0`$ there, giving $`Z=-p_1Y_1\le0`$. This contradiction proves strict order.

[Relabeling](../ThreeBody/LineSpacing.lean#L66) proves the result for every middle body. Each ordinary ray [meets the boundary](../ThreeBody/LineRadius.lean#L47). Strict order [excludes a second meeting](../ThreeBody/OneCutoff.lean#L26).

## When two bodies get close

As the fraction of the span occupied by one gap tends to zero, the span cutoff grows without bound. The [close-pair theorem](ClosePair.md) gives its leading constant and the exact exponent. At a fixed negative energy, halving a sufficiently small gap fraction increases the cutoff by a factor approaching $`2^{1/7}`$.

## Context and limits

Moeckel, Montgomery and Venturelli proved [continuity and coverage near triple collision](https://arxiv.org/pdf/1109.1089#page=1) and discussed numerical evidence about the [range and flat starts](https://arxiv.org/pdf/1109.1089#page=2). The single-cutoff result describes that range along every labeled ray for Newtonian releases from rest. Independent review of the mathematical interpretation and its relation to the literature is welcome.

The theorem gives a precise threshold and a comparison principle. Determining its numerical value for a particular photograph requires additional computation. Allowing arbitrary initial velocities or asking for a later alignment changes the problem.
