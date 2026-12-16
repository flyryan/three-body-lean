# Why two polynomial signs are necessary

[The decision](#the-test) · [Why degree 29](#why-degree-29) · [Why one sign fails](#why-one-sign-fails) · [Lean](#check-the-proofs)

Suppose the two lighter bodies have masses 41 and 59. Write the mass of the heaviest body as $`100q`$. We want to know how far to read the size graph at a binary collision to identify the motion. In this question $`q`$ is a **rational number** at least 0.59.

There are only two possible answers. Below a certain threshold $`d`$ the least sufficient order is 16. Above it the answer is 18. [The full list for real masses](ThreeRatios.md#the-split-41-to-59) also contains three isolated points that require order 19 or 20. All three and the threshold itself are irrational.

**How complicated must an exact test be?** Imagine writing down a finite list of polynomials in $`q`$ with rational coefficients. For each polynomial you learn only whether its value is positive, zero or negative. You can use the answers any way you like. Can you always tell which order is needed?

| What you can use | Enough? |
| --- | --- |
| One polynomial of any degree | No |
| Any finite list of polynomials of degree at most 28 | No |
| Two polynomials of degrees 1 and 29 | Yes |

[Lean checks this exact tradeoff](../ThreeBody/SpaceRarityPhysicalTests.lean#L86) for every fixed positive strength of gravity. The test must work on the whole range $`q\ge0.59`$. The result measures the number and degree of these sign tests. It places no lower bound on running time for an unrestricted algorithm.

If you have an approximate reading, [the measurement calculator](MassPrecision.md) checks which orders are consistent with the error bar.

## The test

Let $`P`$ be the [polynomial with these 30 integer coefficients](../ThreeBody/SpaceRarityDiscData.lean#L806), listed in increasing powers starting with the constant. [The polynomial in the mass ratio](../ThreeBody/SpaceRarityRatioPoly.lean#L16) is

```math
H(q)=q^{29}P(11/q).
```

1. If $`q\le11`$, return **16**.
2. Otherwise, return **18** if $`H(q)>0`$ and **16** if $`H(q)<0`$. The value cannot be zero at a positive rational input.

The first comparison reads the sign of $`q-11`$. The [executable test](../ThreeBody/SpaceRarityQuick.lean#L22) checks $`P(11/q)`$ directly for the second comparison. Since $`q>0`$, these give [the same sign](../ThreeBody/SpaceRarityRatioPoly.lean#L18).

Here is [the narrowest interval checked in Lean](../ThreeBody/SpaceRarityDigits.lean#L20) for $`d`$. The two fractions differ by $`10^{-40}`$. The first needs 16 and the second needs 18.

```text
56.3682527984784941868055636391015431547624
56.3682527984784941868055636391015431547625
```

At $`q=d`$ the answer is [18](../ThreeBody/SpaceRarityPhase.lean#L34). That equality can occur only with real inputs outside this rational test.

## Why degree 29?

The decision changes at $`d`$. If none of a finite collection of nonzero polynomials vanished there, all their signs would stay the same in a small interval around it. We could choose rational inputs on opposite sides with the same answers. So [at least one nonzero polynomial must vanish](../ThreeBody/SpaceRarityQuestions.lean#L49) at this particular irrational number.

[Lean proves the smallest possible degree is 29](../ThreeBody/SpaceRarityExactDegree.lean#L45). Here are the main steps.

1. The collision calculation gives a polynomial equation in an auxiliary variable. At the transition, [its graph touches zero at an interior maximum](../ThreeBody/SpaceRarityDouble.lean#L32). The equation and its derivative vanish together.
2. [An exact polynomial identity](../ThreeBody/SpaceRarityTangent.lean#L35) eliminates the auxiliary variable. The other factor is strictly positive. Consequently $`P(11/d)=0`$.
3. The proof reduces the coefficients modulo the prime 151. A root goes through [29 distinct values under repeated raising to the 151st power](../ThreeBody/SpaceRarityDiscField.lean#L140) before returning to the start. The root returns after 29 applications and the first application changes it. Since 29 is prime, the cycle has length 29. [The degree argument](../ThreeBody/SpaceRarityPrimeDegree.lean#L57) rules out all lower degrees over the rationals.
4. The change of variable $`x\mapsto11/x`$ is its own inverse and [preserves the algebraic degree](../ThreeBody/SpaceRarityExchange.lean#L52) at these nonzero numbers.

This also explains why the degree-ten test in the [general calculator](MassTest.md#how-the-test-works) can coexist with this lower bound. That degree refers to a different variable. The test there examines roots and inequalities. Here the only information comes from polynomial signs in the single mass ratio $`q`$.

## Why one sign fails

There is another real root of $`H`$ [between two thirds and one](../ThreeBody/SpaceRarityRatioPoly.lean#L48). Both ends of that interval are far below the physical threshold, so they need the same order. Yet the polynomial gives different signs there.

Could a clever choice of a higher degree avoid the problem? Factor any nonzero candidate into copies of $`H`$ and a factor that is [nonzero at the relevant roots](../ThreeBody/SpaceRarityFactors.lean#L25). If the number of copies is even, its sign cannot change across $`d`$. If odd, the other root [forces both signs on the low side](../ThreeBody/SpaceRarityMixed.lean#L46). One of those signs also occurs above $`d`$.

In either case [two rational inputs need different answers but give the same sign](../ThreeBody/SpaceRarityTwoSigns.lean#L30). Restrict the input in advance to $`q>11`$ and [one sign does suffice](../ThreeBody/SpaceRarityRatioPoly.lean#L39).

## Check the proofs

Save this as `Review.lean`.

```lean
import ThreeBody.SpaceRarityPhysicalTests
open ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
open Rarity
#check Rarity.diagram
#check Diagram.unique
#check Diagram.degree
#check Diagram.irrational
#check Diagram.rational
#check Cut.precision
#print Cut.quick
#print Cut.Input
#check Cut.Input.correct
#print Cut.Decides
#print Cut.signAt
#check Cut.threshold_degree
#check Cut.needs_degree
#check Cut.needs_two
#check Cut.two_tests
#check Cut.optimal
#eval [59/100,2/3,1,11,Cut.front,Cut.back,70].map Cut.quick
#print axioms Diagram.degree
#print axioms Diagram.irrational
#print axioms Cut.precision
#print axioms Cut.Input.correct
#print axioms Cut.optimal
```

```sh
lake build ThreeBody.SpaceRarityPhysicalTests
lake env lean Review.lean
lake env leanchecker --fresh \
  ThreeBody.SpaceRarityPhysicalTests
```

The example prints `[16, 16, 16, 16, 16, 18, 18]`. For the inputs drawn from either side of the boundary, [Lean also verifies the answers in the kernel](../ThreeBody/SpaceRarityDigits.lean#L18). The [physical input definition](../ThreeBody/SpaceRarityPhysicalTests.lean#L15) and [decision rule](../ThreeBody/SpaceRarityPhysicalTests.lean#L49) specify exactly which comparisons the lower bound covers.

To [regenerate the data](../checks/research/impact_discriminant.py) with the pinned SymPy version, run

```sh
python3 -B checks/research/impact_discriminant.py
```

Add `--emit` for the polynomial elimination table or `--orbit` for the calculation modulo 151. Compare the text between the certificate markers in [the first file](../ThreeBody/SpaceRarityDiscData.lean#L16) and [the second](../ThreeBody/SpaceRarityDiscField.lean#L16). Lean checks the identities independently of the generator.

[All declarations](AuditTwoSigns.md) · [Three exceptions](ThreeRatios.md) · [General calculator](MassTest.md) · [Proof index](ProofIndex.md)
