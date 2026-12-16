# How long can three bodies go without lining up?

[Project](../README.md) · [Proof index](ProofIndex.md#18-the-time-to-the-next-lineup) · [Energy bound](../ThreeBody/FreeTimer.lean#L62) · [Comparison](../ThreeBody/TimeComparison.lean#L27) · [Worked example](../ThreeBody/TimeExample.lean#L34)

Suppose three bodies under Newtonian gravity form a triangle. You know their masses and total energy. The energy is negative and the total angular momentum about the center of mass is zero. Individual bodies can still move sideways. Their contributions to the total angular momentum have to cancel.

**There is a limit to how long they can keep forming a triangle.** You can calculate that limit before following any trajectories. A collision counts as a lineup. The estimate tells you when to expect at least one lineup. It leaves open which body will be in the middle and whether any of them will collide.

## A system with a light third body

Take masses 1, 1 and 0.001. Use units in which the gravitational constant is 1. Set the energy in the center-of-mass frame to −1.

| Information used | Upper bound on the wait | Check |
| --- | ---: | --- |
| Masses and energy, [Tsygvintsev’s Theorem 2.1](https://arxiv.org/pdf/2211.02512#page=4) | 3.14187 to 3.14188 | [Exact interval](../ThreeBody/TimeExample.lean#L50) |
| Same information, equilateral comparison | 2.22755 to 2.22756 | [Exact interval](../ThreeBody/TimeExample.lean#L34) |
| Also know the bodies start at rest | Half the second bound, below 1.11378 | [Release theorem](../ThreeBody/ReleaseTimer.lean#L41) |

The narrow intervals enclose the **upper bounds**. The actual first lineup could occur much earlier. Lean verifies a [reduction exceeding 29.1%](../ThreeBody/TimeExample.lean#L64) between the first two rows. Only the last row assumes zero starting velocities.

## The theorem

Write $`-h`$ for the energy in the center-of-mass frame, where $`h>0`$. Use the mass sum $`M=m_1+m_2+m_3`$ and the pair sum $`A=m_1m_2+m_2m_3+m_1m_3`$. Define

```math
\kappa=G A\sqrt{\frac{A}{M}},\qquad L=\frac{\pi\kappa}{h\sqrt h}.
```

**Any stretch of noncollinear motion** beginning with this energy and zero angular momentum has duration $`T<L`$. The [definition of a stretch](../ThreeBody/FreeMotion.lean#L21) permits any initial velocities. The equations hold on the half-open interval $`[0,T)`$. There is no condition at its far end. A classical solution followed up to $`L`$ must [line up strictly before then](../ThreeBody/LineByEnergy.lean#L20).

**Starting with positions and velocities alone**, [Lean constructs the unique motion to the first lineup](../ThreeBody/InitialLineup.lean#L28) and proves that its time satisfies this same strict bound. There is no need to assume that the solution stays regular for a prescribed length of time. The [position estimate](MovingLineup.md#how-much-farther-can-they-move) covers binary and triple collisions.

**For a release from rest**, [every starting triangle reaches a first lineup](../ThreeBody/LineByEnergy.lean#L44) in a time strictly below $`L/2`$. In particular the limit applies even if the first lineup is a binary or total collision. For one comparison of physical time scales, this bound is $`\sqrt 2`$ times the time an equilateral triangle would take to fall from rest to triple collision at this energy. [Period identity](../ThreeBody/ReleaseTimer.lean#L27)

For releases from rest there is also a [lower bound](../ThreeBody/MinimumTime.lean#L18). If the smallest initial distance is $`2d`$, then the first lineup time satisfies $`T^2\ge d^3/(G(m_1+m_2+m_3))`$. This helps [exclude a whole region of lineup distances](MissingLineups.md).

## Comparison with the literature

Alexei Tsygvintsev already gave an energy-only estimate in [Theorem 2.1, equations (2.5) and (2.6)](https://arxiv.org/pdf/2211.02512#page=4). In his units $`G=1`$. With $`G`$ restored, the formula is

```math
L_{\rm T}=\frac{\sqrt 2\,\pi G}{h\sqrt h}
\sum_{i < j}m_i m_j\sqrt{\frac{m_i m_j}{m_i+m_j}}.
```

[Lean checks the two formulas](../ThreeBody/TimeComparison.lean#L18) and their [exact equality condition](../ThreeBody/TimeComparison.lean#L22). For positive masses,

```math
L\le L_{\rm T}<\sqrt 2\,L,\qquad L=L_{\rm T}\ \Longleftrightarrow\ m_1=m_2=m_3 .
```

The ratio $`L_{\rm T}/L`$ [approaches the upper factor](../ThreeBody/FactorLimit.lean#L44) as two masses stay at 1 and the third tends to zero. Thus the relative reduction approaches $`1-1/\sqrt 2`$, about 29.29%. The [factor is sharp for this comparison](../ThreeBody/FactorRange.lean#L45). How long a physical trajectory can actually avoid a lineup is a further question.

Tsygvintsev’s [later Theorem 2.2](https://arxiv.org/pdf/2407.09800#page=3) uses initial rates and bounds on distances along the motion. Which estimate is better with that extra information depends on the system. The comparison above concerns only the two formulas using masses and energy.

## Proof idea

Use the [same two columns](BrakeMap.md#the-comparison) as in the recovery theorem. They record the triangle after translation has been removed and the masses have been absorbed into the coordinates. Write $`X`$ for the moving pair, and $`R`$ for the symmetric matrix such that $`X'=XR`$. From zero angular momentum and Newton’s equations one gets $`R'=-R^2-L_X`$, with $`X''=-X L_X`$.

Choose **a fixed equilateral triangle** $`Y`$ scaled so that its positive gravitational potential is $`U(Y)=h`$. This reference has moment of inertia $`i=(\kappa/h)^2`$, the smallest possible at that potential. The proof tracks one number $`f=-\mathop{\mathrm{tr}}\nolimits(R Y^\top Y)`$.

1. Conservation of energy gives $`U(X)=h+K\ge h`$. The same convexity inequality as in the [comparison of two falls](BrakeMap.md#the-comparison) gives $`\mathop{\mathrm{tr}}\nolimits(L_X Y^\top Y)\ge 3U(X)-2U(Y)\ge h`$.
2. Differentiation and Cauchy–Schwarz give $`f'\ge f^2/i+h`$. [Lean derivation](../ThreeBody/FreeTrial.lean)
3. Set $`d=\sqrt{ih}`$. The angle $`\arctan(f/d)`$ increases at least as fast as $`d/i=h\sqrt h/\kappa`$. It has less than $`\pi`$ radians left to travel. [A tighter bound uses the initial value](../ThreeBody/FreeTimer.lean#L51).
4. Starting from rest sets the angle to zero. Only $`\pi/2`$ radians remain. The kinetic energy becomes [strictly positive](../ThreeBody/BrakeShrink.lean#L59) before contact, so the time inequality is [strict](../ThreeBody/BrakeTimer.lean).

The difference between the two mass factors can be checked separately. Apply the [weighted inequality](../ThreeBody/ShapeMinimum.lean#L45) with weights $`m_i m_j/M`$ and lengths $`\sqrt{(m_i+m_j)/(m_i m_j)}`$. The weighted sum of squared lengths is 2. Equality requires all three artificial lengths to agree, which forces equal masses. [Formal calculation](../ThreeBody/TimeFactors.lean#L66)
