# When one more binary place loses information

[Try it](#try-it) · [The complete rule](#the-complete-rule) · [Changes of unit](#changes-of-unit) · [Lean](#check-the-proofs)

Suppose two lighter bodies have masses 41 and 59. The heaviest has mass $`100q`$. We want to know how many coefficients of the [size graph at a binary collision](Twenty.md) will identify the motion. Assume $`q\ge0.59`$ is a fraction with denominator at most 11 in lowest terms.

**Rounding $`q`$ to the nearest quarter always gives enough information. Rounding to the nearest eighth can leave two different answers.** The instrument reports just one number. It rounds the true value directly, with halves rounded up.

Consider $`620/11`$ and $`451/8`$. The first ratio requires order 16 and the second requires order 18. These are the closest allowed ratios with different answers.

| Grid | First ratio rounded | Second ratio rounded |
| --- | ---: | ---: |
| Quarters | 56.25 | 56.5 |
| Eighths | 56.375 | 56.375 |
| Sixteenths | 56.375 | 56.375 |
| Thirty-seconds | 56.375 | 56.375 |
| Sixty-fourths | 56.359375 | 56.375 |

The quarter grid has a rounding boundary at 56.375. The first ratio falls just below it. The second sits on it and rounds up. The eighth grid has a point exactly there, so the instrument sends the same value for both.

We are deciding which **exact** coefficients to collect, with the energy unknown. Identifying the trajectory still requires the masses and gravity. A [separate test](LightSplit.md#what-rounding-changes) concerns a measurement of the lighter masses.

## Try it

Let $`D`$ be the denominator limit and $`n`$ the number of binary places after the point. The instrument sends the integer

```math
z=\left\lfloor 2^n q+\tfrac12\right\rfloor.
```

From the repository root, after [setting up Lean](Verification.md), run

```sh
lake build ThreeBody.SpatialRoundingHistory
lake env lean --run MassPrecision.lean --rounded 11 100 1000000 2000000
lake env lean --run MassPrecision.lean --grid 11 3
lake env lean --run MassPrecision.lean --grid 11 2
```

* `--rounded` gives the first two working precisions and the sharp relative error limit.
* `--grid` checks a single precision. At three places, code 451 fits both fractions above. At two places, a valid code at most 225 means order 16. Larger valid codes mean 18.

| $`D`$ | Exactly which $`n`$ work | With arbitrary error at most $`2^{-n}`$ |
| ---: | --- | --- |
| 11 | 2 or 6 and above | 8 and above |
| 100 | 9 or 11 and above | 12 and above |
| 1,000,000 | 34 or 36 and above | 38 and above |
| 2,000,000 | 34 or 41 and above | 42 and above |

For every denominator limit [from 1,297,223 to 3,690,844 inclusive](../ThreeBody/SpatialRoundingExample.lean#L29), **34 works, each of 35 through 40 can fail, and every precision from 41 on works**. At a limit of two million, code 61977549389344 at 40 places fits both $`73122194/1297223`$ and $`67462145/1196811`$.

## The complete rule

For any positive denominator limit, take the [two closest opposing ratios](MassPrecision.md#the-exact-limit) $`L<R`$. A precision works if and only if it gives them different codes. If the codes agree, the reading is ambiguous. If they differ, the [decoder](../ThreeBody/SpatialRoundingImpact.lean#L25) compares the incoming code with the code for $`L`$.

**The first two working precisions give the entire answer.** Call them $`i<j`$.

* A [single rounded reading](../ThreeBody/SpatialRoundingProfile.lean#L55) works exactly at $`i`$ and at every precision from $`j`$ on. The calculator [finds both](../ThreeBody/SpatialRoundingProfile.lean) by a finite search.
* If you keep [all the rounded readings](../ThreeBody/SpatialRoundingHistory.lean#L19) through $`n`$, you can decide as soon as $`n\ge i`$. No earlier collection will do.
* A measurement with [arbitrary absolute error](MassPrecision.md), bounded by $`2^{-n}`$, needs [exactly one or two places](../ThreeBody/SpatialRoundingBudget.lean#L45) beyond $`j`$. Its error can fall anywhere inside the stated range.

The reason [two successes suffice](../ThreeBody/SpatialRoundingResolution.lean#L42) applies to any nonnegative rational measurement and any quantity to be inferred. Suppose two inputs have different answers. The interval between their measurements must contain a rounding boundary at each successful precision, excluding the left endpoint and including the right. At the finer precision $`j`$ the earlier boundary lies on the grid, while the new boundary lies halfway between grid points. The measurements must therefore differ by **more than** $`2^{-(j+1)}`$. No finer rounding interval can hold both. The proof also gives [a decoder](../ThreeBody/SpatialRoundingRepair.lean#L47) for an arbitrary reading accurate to $`2^{-(j+2)}`$.

## Changes of unit

What if we change the unit on the instrument? Fix a positive rational unit $`u`$ in advance. It now rounds $`q/u`$. The actual masses and their collision orders stay the same.

For the two opposing ratios define

```math
K=\frac{L+R}{R-L}.
```

This is an odd integer. Write $`L=l/a`$ and $`R=r/b`$ in lowest terms. Their cross products differ by one, so $`K=lb+ra`$ is the sum of consecutive integers.

**Exactly the same number controls two questions.**

1. Suppose a precision works. To guarantee success again after $`m>0`$ extra binary places, whatever the unit and starting precision, [we need exactly](../ThreeBody/SpatialRoundingScale.lean#L34) $`2^m\ge K`$.
2. Suppose a reading $`p`$ can have any error up to $`\varepsilon q`$. For this [relative error model](../ThreeBody/SpatialRoundingGuarantee.lean#L39), a rule that always works exists exactly when $`\varepsilon<1/K`$. At equality, the two inputs can both report $`2LR/(L+R)`$.

Take $`\varepsilon=2^{-m}`$. The tests agree because $`K`$ is odd and $`2^m`$ is even. [Lean proves the equivalence](../ThreeBody/SpatialRoundingGuarantee.lean#L50).

For the first limit, an earlier rounding boundary becomes a grid point. If the two ratios get the same finer code, [it must be that grid point](../ThreeBody/SpatialRoundingLimits.lean). Fitting both inside its cell forces $`2^m(R-L)<L+R`$. Conversely, choose $`u=L+R`$. Then the scaled ratios straddle one half symmetrically. Rounding to a whole number separates them. Every positive precision with $`2^m<K`$ puts both in the cell centered at one half.

This gives [arbitrarily long runs of failed precisions](../ThreeBody/SpatialRoundingLong.lean#L40) as the denominator limit grows. We choose the unit using the two endpoints for that limit, before seeing the unknown ratio. Whether arbitrarily long runs occur in the original fixed unit is a separate question.

## Check the proofs

Save the following as `Review.lean`.

```lean
import ThreeBody.SpatialRoundingHistory
open ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
open Reading.Grid
#print Reading.nearest
#print Success
#print InUnits
#print Relative
#check noisy
#check persistent
#check valid
#check use_grid
#check six
#check history
#check bridge
#check worst
#check blocks
#check relative
#check same_limit
#eval [11,100,1000000,2000000].map places
#print axioms persistent
#print axioms valid
#print axioms use_grid
#print axioms six
#print axioms history
#print axioms bridge
#print axioms same_limit
#print axioms blocks
```

```sh
lake env lean Review.lean
lake env leanchecker --fresh ThreeBody.SpatialRoundingHistory
python3 -B checks/research/impact_rounding.py --run
```

The evaluation gives `[(2, 6), (9, 11), (34, 36), (34, 41)]`. Lean checks [the examples with 100 and a million](../ThreeBody/SpatialRoundingExample.lean#L41) and the six-place gap directly in the kernel. [The Python calculation](../checks/README.md#checking-direct-rounding) compares 62 denominator limits with Lean and tries 186 changes of unit. The parser and the execution of the commands are outside the formal proofs.

[All declarations](AuditRounding.md) · [The calculator](../MassPrecision.lean) · [Measurement limits](MassPrecision.md) · [Proof index](ProofIndex.md)
