# How a body that escapes forever can keep getting closer

[3–4–5 proof](../Orbits.lean#L68) · [36–77–85 proof](../Orbits.lean#L78) · [General criterion](../ThreeBody/SpatialSightCriterion.lean#L55) · [Audit](AuditReversals.md)

Imagine watching the escaping body from one member of the remaining pair. As your own orbit swings you toward it, **the distance between you can shrink even though the escape is permanent**. In both right triangles this happens again and again, however long you wait.

## What the observer measures

Call the escaping body A and the others B and C. An increasing distance has a positive rate of change. A negative rate means the bodies are getting closer. Write $`T`$ for the period of the orbit that B and C approach as time goes on.

| Starting triangle | During every sufficiently late interval of length $`T`$ |
| --- | --- |
| [3–4–5](../Orbits.lean#L73) | At one instant A closes on one companion faster than 8 units of distance per unit time while receding from the other faster than 8. |
| [36–77–85](../Orbits.lean#L82) | The corresponding rates both exceed 22 in magnitude. |

In each trajectory we can **fix the same companion for every interval**. The statement [allows either B or C](../ThreeBody/SpatialSightObserve.lean#L39). It does not identify which one or exclude the other. At a different instant in each interval, A recedes from **both**.

Consequently, the distance to that fixed companion has [a local minimum and a local maximum](../ThreeBody/SpatialSightRecord.lean#L42) inside every sufficiently late interval of length $`2T`$. Its rate of change is zero at each. The proof gives no numerical starting date or count of all turning points.

Both examples include the exact release from rest and [independent changes in all 18 position and velocity coordinates](Speeds.md#two-checked-examples). For every such launch, the rates of change of **both** long distances keep varying. Even their absolute values have no limits.

## Three different questions

Let $`r(t)`$ be the vector from B to A. The same distinctions hold for C.

* **How fast is the gap growing on average?** The distance divided by elapsed time, $`\lVert r(t)\rVert/t`$, tends to a positive constant.
* **How fast does A move relative to B?** Its [relative speed](Speeds.md) is $`\lVert r'(t)\rVert`$. A sideways motion contributes to this quantity.
* **How fast is the gap changing right now?** The [derivative of distance](../ThreeBody/SpatialSightRates.lean#L36) is $`\langle r/\lVert r\rVert,r'\rangle`$. Only motion along the line of sight contributes.

## When can the rate of change settle down?

Consider any [limiting Kepler orbit](Kepler.md) with positive minimum separation and a positive escape speed. Let $`W`$ be the limiting velocity of A relative to the center of mass of B and C. Write $`n=W/\lVert W\rVert`$, and let $`X,Y`$ be the relative position and velocity of C with respect to B on the limiting orbit. Its angular momentum per unit of reduced mass is $`J=X\times Y`$.

[Lean proves](../ThreeBody/SpatialSightCriterion.lean#L55) that the signed rate for either long side has a limit **exactly when the escape direction is perpendicular to the orbital plane**. Taking the absolute value gives the same test. The orbit can be elliptical. For both full relative speeds to have limits, the orbit must [also be circular](Speeds.md#when-both-speeds-can-settle-down).

To see why, the rates for AB and AC approach these two periodic functions, with errors tending to zero,

```math
\begin{gathered}
\lVert W\rVert+\frac{m_C}{m_B+m_C}\langle n,Y(t)\rangle,\\[5pt]
\lVert W\rVert-\frac{m_B}{m_B+m_C}\langle n,Y(t)\rangle .
\end{gathered}
```

A nonconstant repeating function keeps returning to different values. [The difference between the largest and smallest projection](../ThreeBody/SpatialSightWidth.lean#L51) in the nonconstant case is

```math
\max_t\langle n,Y(t)\rangle-\min_t\langle n,Y(t)\rangle
= 2G(m_B+m_C)\,\frac{\lVert n\times J\rVert}{\lVert J\rVert^2}.
```

For both right triangles, [conservation of angular momentum](../ThreeBody/SpatialSightInclination.lean#L59) gives $`\lVert n\times J\rVert\ge0.99\lVert J\rVert`$, even after the allowed perturbations. The [two finite observations](Speeds.md#two-checked-examples) bound $`\lVert J\rVert`$ from above. This forces a large positive or negative projection on the limiting orbit. The [strict numerical margins](../ThreeBody/SpatialSightReversal.lean#L37) survive the vanishing errors in [the physical rates](../ThreeBody/SpatialSightRates.lean#L59).

## Reproduction

```sh
lake build ThreeBody.SpatialSightRecord
lake env leanchecker --fresh ThreeBody.SpatialSightRecord
```

This checks the analysis and its application given the finite trajectory certificates. For the entire calculation from the starting triangles, follow [the combined replay instructions](Kepler.md#reproduction). The four [distance theorems](../Orbits.lean#L66) use the checked arithmetic there.
