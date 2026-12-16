# One whole number per unit of time

[Integer readings](../ThreeBody/SpaceFlyoutCoulombCadence.lean#L78) · [Timing and measurement errors](../ThreeBody/SpaceFlyoutCoulombNoisy.lean#L61) · [The seven outcomes](FinalMotion.md#the-seven-outcomes) · [Lean audit](AuditSizeSamples.md)

Imagine a camera that takes one picture every second. It throws away the picture and saves one number for how spread out the bodies are, rounded down to a whole number. **The infinite list still distinguishes all seven kinds of final motion.** Any finite number of entries can be wrong, by any amount.

This is a statement about what the entire record determines. It gives no deadline after which a finite list of readings must settle the answer. Comparing [exact derivatives at a single instant](FiniteRecord.md) is a different test.

## What to measure

Assume a Newtonian motion in space with positive masses and gravity, [continued through two-body collisions](Spatial.md), that lasts for every future time. The observer knows the masses and the gravitational constant. Take $`I`$ to be the [moment of inertia about the center of mass](FinalMotion.md). At each nonnegative integer $`n`$ record

```math
a_n=\left\lfloor\sqrt{I(n)}\right\rfloor.
```

Keep the unit of time and the units of the measurement fixed. For example, if the square root is 12.9 at one observation, save 12. To apply the [classification by limits](FinalMotion.md#how-to-read-the-coefficients), use $`12^2=144`$ until the next observation. In general use the graph

```math
p(t)=a_{\lfloor t\rfloor}^2.
```

[Lean proves](../ThreeBody/SpaceFlyoutCoulombCadence.lean#L78) that the unique outcome read from this graph agrees with the classification from the actual distances. This includes the mass of a body that separates from a pair. Two bodies of the same mass may remain indistinguishable.

## What survives errors?

The [more general theorem](../ThreeBody/SpaceFlyoutCoulombCadence.lean#L68) takes readings $`b_n`$ of the inertia itself. Suppose the true sampling time is $`v_n`$. For some fixed $`K\ge 0`$, require only that for all sufficiently large $`n`$,

```math
\begin{gathered}|v_n-n|\le K,\\ |b_n-I(v_n)|\le K(1+\sqrt{I(v_n)}).\end{gathered}
```

In this case hold $`b_n`$ until the next observation. The reader needs neither $`K`$ nor the individual timing errors. The errors may be biased or correlated. The bound allows rounding the square root because changing a number by at most one changes its square by at most twice its original magnitude plus one.

The [continuous version](../ThreeBody/SpaceFlyoutCoulombSample.lean#L45) permits a time error at every instant. If a single such record is consistent with two different launches of the same masses under the same gravity, [their physical outcomes must agree](../ThreeBody/SpaceFlyoutCoulombNoisy.lean#L69).

## Why a short return is hard to miss

The tricky case is a system that keeps returning after increasingly large excursions. For an arbitrary graph a short dip between readings could vanish entirely from the record. [A bound on how far the bodies can spread in a fixed time](../ThreeBody/SpaceFlyoutCoulombGaps.lean#L77) applies near each return. A bounded timing error can increase the bound we see on those visits, while leaving infinitely many bounded readings.

For a system that separates, the [classification](FinalMotion.md#how-to-read-the-coefficients) uses the leading growth and progressively smaller terms. Even when inertia grows quadratically, a time error bounded by a constant and rounding the square root each contribute at most order $`t`$ to the error. That is smaller than the $`t\log t`$ term needed to resolve the closest cases. The proof checks the other rates and the returns separately.

The [energy and periodic separation result](EnergyRecord.md) asks for more precise information. Whole-number readings alone have no such guarantee here.

## Check in Lean

After the [library build](Verification.md), save this as `Check.lean` and run `lake env lean Check.lean`.

```lean
import ThreeBody.SpaceFlyoutCoulombCadence
open ThreeBody.Space.Tidal.LongRange
open Inertia
#print Sample
#check compatible
#check cadence
#check integer_scale
#print axioms integer_scale
```

For review, compare the [rule using only a scalar function](../ThreeBody/SpaceFlyoutCoulombReadout.lean#L41) with the [one using actual distances](../ThreeBody/SpaceFlyoutCoulombReadout.lean#L46). Check the use of “eventually” in the hypothesis on the integer readings. It allows any finite set of damaged entries, with no guarantee for infinitely many arbitrary changes.
