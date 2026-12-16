# Which way must the triangle turn?

[Project](../README.md) · [Test your velocities](ExactLaunch.md) · [Shape change](ShapeRate.md) · [Proof index](ProofIndex.md#15-which-way-the-sides-turn)

Imagine holding one end of a telescope and aiming it at a second body. The third body is somewhere off to the side. If all three are going to meet without first lining up, **which way does the telescope have to turn?**

## A rule that works for any masses

Take a triangle with three different side lengths. Pick the side of **middle length**. Stand at the end farther from the third body and look toward the nearer end.

**The line of sight must start turning away from the third body.** If it turns toward that body, or the two endpoints move straight toward each other without turning, a direct triple collision is impossible.

The [theorem in Lean](../ThreeBody/MiddleDirection.lean#L54) works for every positive choice of masses and every energy. If two side lengths tie, apply the same rule to either tied side, provided the third length differs. It also applies at any later point of a direct fall while the triangle is still uneven. A collision after an earlier lineup is a different question.

For example, put the bodies at $`(0,0)`$, $`(3,0)`$ and $`(0,4)`$. The side of length four runs up the vertical axis. The top is five units from the remaining body, the bottom only three. Looking down from the top, the bottom must move to the left relative to the top. The [two examples you can run](ExactLaunch.md#run-the-examples) illustrate how to test all three sides at once.

## Can we fix the launch by changing the speed?

In the [17–26–41 example](ShapeRate.md#a-launch-that-fails-the-test), all three sides get shorter. At modest speeds the triangle becomes more equilateral too slowly to reach a direct collision. What if we keep the same velocity directions and multiply all three velocities by the same number?

**No multiplier works.** [Lean checks this for every real number](../ThreeBody/TurnExamples.lean#L32), including zero and negative multipliers. It also [allows the first body to have any velocity whatsoever](../ThreeBody/UnequalTurn.lean#L34) as long as the other two have no sideways motion relative to each other.

Here the offending side is actually the shortest. Measure along it from mass 26 at zero to mass 41 at one. The pair’s center of mass lies at $`41/67`$. The perpendicular projection of mass 17 lands just beyond that, at $`8/13`$. The [difference](../ThreeBody/UnequalTurn.lean#L15) is only $`3/871`$ of the side length. The line from 26 to 41 has to turn away from 17. The proposed velocities [change only this side’s length](../ThreeBody/UnequalTurn.lean#L23).

At every nonnegative energy in this family [exactly one other launch works](../ThreeBody/UnequalTurn.lean#L46), with the same center velocity. Knowing that the successful launch exists does not tell us the three velocities.

## The test for any directed side

Label the chosen side from 2 to 3. Write $`a,b,c`$ for the **squared** lengths of sides 12, 23 and 13, respectively. Put $`S=a+b+c`$, $`p=m_2+m_3`$ and $`d=m_2-m_3`$. Define

```math
\begin{gathered}
R^2=2\big((a-b)^2+(b-c)^2+(c-a)^2\big),\\[5pt]
F=3p(a-c)+d(3b-S).
\end{gathered}
```

Whenever $`F>0`$ and $`F^2>d^2R^2`$, the [turning theorem](../ThreeBody/MiddleDirection.lean#L41) requires

```math
\begin{gathered}
\|x\|^2 w\cdot u-(x\cdot u)(w\cdot x)<0,\\[5pt]
x=q_3-q_2,\quad w=v_3-v_2,\quad u=q_1-q_2.
\end{gathered}
```

Divide the left side by $`\|x\|^2`$ to get the dot product of the sideways part of $`w`$ with $`u`$. A positive sign means turning toward body 1. The [program](../ThreeBody/ExactDirection.lean) checks both directions of all three sides. It uses only rational arithmetic here.

For the middle side we have $`a\ge b\ge c`$ with $`a>c`$. Then $`3(a-c)-|3b-S|\ge R`$, so $`F\ge pR>|d|R`$. This [removes the masses from the rule](../ThreeBody/TurningSide.lean#L31). When the two endpoint masses are equal, the test works on any side whose endpoints are at different distances from the remaining body.

## Why the direction is forced

Here are the main steps of the proof. Write $`y=p u-m_3x`$, which points from the pair’s center of mass toward body 1. Set

```math
\begin{gathered}
\Delta=\|x\|^2\|y\|^2-(x\cdot y)^2,\qquad h=\frac{x\cdot y}{\sqrt{\Delta}},\\[5pt]
j=\frac{\|x\|^2(w\cdot y)-(x\cdot y)(w\cdot x)}{\sqrt{\Delta}}.
\end{gathered}
```

The quantity $`h`$ measures how far the projection lies toward body 3 in units of perpendicular height. The sign of $`j`$ is the sign of the turn. Before the lineup, $`\Delta>0`$. Total angular momentum vanishes in a direct fall. [Newton’s equations then give](../ThreeBody/PairArc.lean#L69)

```math
\begin{gathered}
h'=\frac{\|y\|^2+K\|x\|^2}{\Delta}j,\\[5pt]
j'=\frac{Gm_1}{p}\sqrt{\Delta}\left(c^{-3/2}-a^{-3/2}\right),\\[5pt]
K=\frac{m_2m_3(m_1+m_2+m_3)}{m_1}.
\end{gathered}
```

Let $`z=48A^2/S^2`$ be the [shape measure](ShapeRate.md#calculating-the-test-from-one-observation). It increases toward one in a direct fall. Use the threshold

```math
H(z)=\frac{d+|d|\sqrt{1-z}}{\sqrt{3z}\,p}.
```

1. The two polynomial tests above say exactly that [the initial offset exceeds the threshold](../ThreeBody/TurningSide.lean#L62).
2. The threshold [cannot rise as the shape improves](../ThreeBody/PairThreshold.lean#L32). Whenever $`h>H(z)`$, body 1 is [closer to 3 than to 2](../ThreeBody/PairThreshold.lean#L42), so $`j'>0`$.
3. Suppose $`j`$ starts at zero or above. Then $`h`$ cannot decrease while it stays above the threshold. This keeps $`j`$ increasing. The [comparison argument](../ThreeBody/PairBarrier.lean#L48) keeps $`h`$ at or above its initial value throughout the fall.
4. Yet [the limiting equilateral shape](../ThreeBody/PairLimit.lean#L42) requires $`h\to H(1)`$, strictly below that initial value. Hence $`j`$ had to start negative.

The proof uses the same kind of pair coordinates as Link, Osburg, Scholz and Quaschner’s [analysis of bodies released from rest](https://arxiv.org/pdf/2611.41774#page=15). Their side-ordering theorem assumes equal masses and zero starting velocities. Here the assumption is a future direct collision. The conclusion restricts the starting velocities. See [references](References.md#triangle-shape-during-collapse) for related results.
