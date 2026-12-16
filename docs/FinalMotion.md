# Can one measurement reveal the final motion?

[Exact statement in Lean](../ThreeBody/SpaceFlyoutCoulombReadout.lean#L105) · [Proof index](AuditFinalMotion.md) · [Repeated collisions](LateReturns.md)

Imagine seeing one number on a screen. It measures how far the three bodies have spread out. You know the masses and the strength of gravity. You cannot see the triangle or measure any velocity.

**The long-term behavior of this number determines which of seven things happens to the system.** When one body’s distances grow faster than the distance inside the other pair, it even tells you that body’s mass. The theorem uses limits as time tends to infinity. A finite stretch of the graph can be misleading.

The measurement is the [moment of inertia about the center of mass](../ThreeBody/PhysicalData.lean#L48). If $`M=m_1+m_2+m_3`$ and $`r_{ij}`$ is the distance between two bodies, then

```math
I(t)=\frac{1}{M}\sum_{i < j}m_i m_j r_{ij}(t)^2.
```

Positions and velocities may be three-dimensional. The bodies are Newtonian point masses with positive masses and $`G>0`$. The motion starts at three distinct positions and exists for every future time. [Two-body collisions](Spatial.md) are allowed. A motion ending in triple collapse falls outside that last assumption.

[One whole number per unit of time](SizeSamples.md) suffices to apply the classification below, even if some early readings are completely wrong. [A more precise record](EnergyRecord.md) can reveal energy and the repeating pattern of a close pair’s separation.

If instead we can compare exact derivatives at launch, [a finite list](FiniteRecord.md) determines whether two size records match at every time. Under common masses and gravity, matching records imply the same outcome here.

In both outcomes with a bounded pair and one departing body, [a single periodic relative motion](SlowPair.md) predicts where the pair will be in its cycle. When its distance keeps varying, [a mass test](Weigh.md) uses both long-term growth and this variation.

## The seven outcomes

The first two rows use the largest distance between any two bodies. In the other five, each pair has one of three behaviors. **Bounded** means it stays within a fixed distance. **Fast** means at least linear growth at late times. **Slow** means the distance tends to infinity while the distance divided by time tends to zero. In these slow cases the characteristic growth is $`t^{2/3}`$.

| Final motion | What happens to the distances |
|---|---|
| Bounded | All three stay bounded. |
| Oscillatory | The largest becomes arbitrarily big and keeps coming back below a fixed level. |
| Hyperbolic | All three grow fast. |
| Parabolic | All three grow slowly. |
| Hyperbolic–elliptic | Two grow fast. The third stays bounded. |
| Hyperbolic–parabolic | Two grow fast. The third grows slowly. |
| Parabolic–elliptic | Two grow slowly. The third stays bounded. |

In the last three rows, the two distances with the same growth type share a body. The measurement identifies its mass. If several bodies have that mass, the result gives no label to distinguish them. The term *elliptic* in this table allows a [bounded pair that keeps colliding](Recurrence.md).

The [physical test](../ThreeBody/SpaceFlyoutCoulombReadout.lean#L46) uses only the distances, including [all choices of labels](../ThreeBody/SpaceFlyoutCoulombPace.lean#L82). The [measurement test](../ThreeBody/SpaceFlyoutCoulombReadout.lean#L41) uses only the masses, $`G`$ and $`I`$. [Lean proves](../ThreeBody/SpaceFlyoutCoulombReadout.lean#L105) existence, uniqueness and agreement of the two answers. The [additional conclusions](../ThreeBody/SpaceFlyoutCoulombReport.lean#L82) describe energy signs and limiting motions. No energy or time derivative is supplied to the measurement test.

## Why the leading term can hide the answer

Suppose the graph starts to look like $`at^2`$ for some positive constant $`a`$. All three distances could be growing quickly. Or two bodies could stay close together while the third escapes. Both produce a quadratic graph. There is also a third possibility in which the closer pair drifts apart slowly.

The way to distinguish them is to subtract $`at^2`$. A contribution of order $`t^{4/3}`$ reveals a slowly separating pair. If that contribution vanishes, the coefficient of $`t\log t`$ distinguishes a bounded pair from three bodies that all fly apart.

## How to read the coefficients

A bounded graph gives the bounded case. An unbounded graph with [arbitrarily late returns below one fixed value](../ThreeBody/SpaceFlyoutCoulombReturns.lean#L40) gives the oscillatory case. Otherwise $`I(t)\to\infty`$. Use the [successive limits](../ThreeBody/SpaceFlyoutCoulombMeasurements.lean#L32)

```math
\begin{gathered} a=\lim_{t\to\infty}\frac{I(t)}{t^2},\\ c=\lim_{t\to\infty}\frac{(I(t)-at^2)^3}{t^4}. \end{gathered}
```

When $`a>0`$ and $`c=0`$, the following limit exists and is positive.

```math
b=\lim_{t\to\infty}\frac{I(t)-at^2}{2t\log t}.
```

Cubing the residual makes the fractional power easier to handle. The factor of two in the last formula matters. To read off a mass, let $`i`$ be a candidate for the isolated body and $`j,k`$ the other two. Calculate

```math
\begin{gathered} K^2=\frac{G^2}{M}\left(\sum_{i < j}m_i m_j\right)^3,\\ P_i=\frac{G^2}{M}\big(m_i(m_j+m_k)\big)^3,\\ S_i=\frac{81G^2}{4}\frac{(m_jm_k)^3}{m_j+m_k}. \end{gathered}
```

| Reading | Final motion |
|---|---|
| $`a>0,\ c=S_i`$ | Hyperbolic–parabolic |
| $`a>0,\ c=0,\ ab^2=P_i`$ | Hyperbolic–elliptic |
| $`a>0,\ c=0,\ ab^2\ge K^2`$ | Hyperbolic |
| $`a=0,\ c=81P_i/4`$ | Parabolic–elliptic |
| $`a=0,\ c\ge81K^2/4`$ | Parabolic |

The [five conditions](../ThreeBody/SpaceFlyoutCoulombSignatures.lean#L61) are disjoint because the limits are unique and [the mass coefficients obey a strict inequality](../ThreeBody/SpaceFlyoutCoulombThresholds.lean#L41), $`P_i<K^2`$. If two candidates share the same value of $`P_i`$, [their masses are equal](../ThreeBody/SpaceFlyoutCoulombTag.lean#L64). [The same argument about labels](../ThreeBody/SpaceFlyoutCoulombTag.lean#L71) applies to $`S_i`$. The table applies to traces of actual solutions. It gives no test that an arbitrary supplied graph comes from three gravitating bodies.

### Example with masses 3, 4 and 5

With $`G=1`$ the three possible values of $`P_i`$ are $`27^3/12`$, $`32^3/12`$ and $`35^3/12`$. The all-fast threshold is $`47^3/12`$. A graph with positive $`a`$, zero $`c`$ and $`ab^2=27^3/12`$ therefore identifies mass 3 as the escaping body and 4 and 5 as the bounded pair.

These numbers illustrate the rule by substitution. [The separate proof for Burrau’s triangle](Burrau.md) starts with the exact positions and zero velocities and proves that escape, including a positive lower bound on all three distances. The scalar classification by itself leaves open whether the bounded pair ever collides.

## What to compare with the literature

The seven types are classical. See Chazy’s [1922 work](https://www.numdam.org/item/ASENS_1922_3_39__29_0.pdf#page=56), [1929 account](https://www.numdam.org/item/JMPA_1929_9_8__353_0.pdf#page=2) and [a modern description of the logarithmic expansion](https://arxiv.org/pdf/1910.05871#page=1). The table uses distances and their growth. [Individual speeds](Speeds.md#comparison-with-the-literature) can oscillate indefinitely when one body leaves a bounded pair.

The question for independent review is whether these **scalar limits alone**, including the mass tests and the allowance for repeated binary collisions, have already been used to distinguish all seven cases. Known expansions suggest several of the formulas directly. Historical priority is open.

## Reproduce the proof

Use the [pinned toolchain](Verification.md) and run

```sh
lake build ThreeBody.SpaceFlyoutCoulombReadout
lake env leanchecker --fresh ThreeBody.SpaceFlyoutCoulombReadout
```

Save the following as `Review.lean` and run `lake env lean Review.lean`. Check the two definitions independently before reading the equivalence.

```lean
import ThreeBody.SpaceFlyoutCoulombReadout
open ThreeBody.Space.Tidal.LongRange.Inertia
#print Reading
#print Fate
#print UnboundedTrace
#print Distances
#print Facts
#check scalar_readout
#print axioms scalar_readout
```

[Audit the individual steps](AuditFinalMotion.md) · [What one measurement reveals at launch](ResearchMap.md#5-how-much-can-one-measurement-reveal) · [What remains open](../README.md#how-close-are-we-to-a-general-solution)
