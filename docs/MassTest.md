# Which order do these three masses need?

[Try the calculator](#try-the-calculator) · [Two ratios](#two-ratios-are-enough) · [How the test works](#how-the-test-works) · [Lean](#check-the-proofs)

**For masses 3, 4 and 5, order 16 always identifies the motion. For masses 7000, 41 and 59, the answer is 18.** We can decide this from the masses alone, before seeing a trajectory.

Here is the question the calculator answers. Two bodies collide while the third stays separate. You know the three masses and gravity. You record the moment of inertia $`I`$ about the center of mass, a single measure of how spread out the bodies are. At the collision time $`\tau`$, use the signed cube root of elapsed time as a clock.

```math
I(\tau+u^3)=\sum_{k\ge0}J_k u^k.
```

How far along this list must you read to identify **one complete motion** in every case? The answer is the last index you need when you start at zero. No energy, angular momentum or identity of the colliding pair is supplied. We count motions up to a fixed change of frame and exchanges of equal masses.

The result concerns [exact coefficients at a binary collision](Twenty.md). It does not predict whether a particular launch will collide. To see how many separate questions can give a finite list, and how accurate a final size measurement must be to tell its members apart, see [Six numbers at a collision](SixNumbers.md).

## Try the calculator

From the [repository root](../README.md), with the [Lean dependencies installed](Verification.md), run

```sh
LEAN_NUM_THREADS=2 lake build \
  ThreeBody.SpatialMassInputsExamples
lake env lean --run MassOrder.lean \
  3 4 5 7000 41 59 1000000 1 1
```

The last number on each line is the answer.

```text
3 4 5 16
7000 41 59 18
1000000 1 1 16
```

Use positive integers, fractions such as `41/100` or decimals such as `0.41`. Each input is an exact rational number. You can give the masses in any order. [Changing the common mass unit](../ThreeBody/SpatialMassInputsUnits.lean#L90) leaves the answer unchanged, even if the conversion factor is irrational.

[Lean proves all four outcomes occur](../ThreeBody/SpaceFlyoutCoulombImpactKnownFour.lean#L61) for positive real masses, at every positive value of gravity. [Knowing in advance the date of the first collision](../ThreeBody/SpatialPrescribedOrderFour.lean#L60) leaves these outcomes unchanged.

| Least guaranteed order | An example | Evidence |
| --- | --- | --- |
| 16 | 3, 4, 5 | [Direct Lean computation](../ThreeBody/SpatialMassInputsExamples.lean#L67) |
| 18 | 7000, 41, 59 | [Exact program value](../ThreeBody/SpatialMassInputsRegion.lean#L65) and [a family of mass ratios](#two-ratios-are-enough) |
| 19 | A heavy third body and two in the ratio 41 to 59 | [Existence and matching upper bound](../ThreeBody/SpaceFlyoutCoulombImpactKnownNineteen.lean#L95) |
| 20 | A different third mass and the same pair ratio | [Two motions still agree at 19](MoreOrbits.md#two-motions-with-the-same-three-masses) and [20 always works](Twenty.md) |

**Keep the exact masses.** For the split 41 to 59, [exactly three values of the heaviest mass give these last two answers](ThreeRatios.md#the-split-41-to-59). All three are irrational. If you enter a nearby decimal, the calculator correctly returns 18 for that decimal. For any split, [at most three choices of the heaviest mass](ThreeRatios.md#which-masses) can require order 19 or 20.

[The complete rule for positive real masses](Thresholds.md#all-positive-masses) determines where 16 stops working. If the two lighter masses are unequal, increase the heaviest mass past the threshold and the answer stays at 18 except on two finite lists.

[The first ratio where any split requires 18](CriticalMass.md) is about 11.70129. At that exact ratio only one split does. [Four verified inputs per heavy mass](MillionSplits.md) determine the answer for every integer split in three complete examples. [Both numbers at the boundary are irrational](CriticalAlgebra.md), so a rational mass triple can only approach this particular boundary.

When the two lighter masses are whole numbers with a known total, [one search](GridSearch.md#try-the-search) can classify every split near that first ratio.

[The number of exceptional choices](LightSplit.md#the-count) is known for every split. With the two lighter masses 42 and 58, for example, there are none.

For rational inputs with this split there is a [shorter test with two polynomial signs](TwoSigns.md). It decides on which side of the degree-29 boundary the mass ratio lies. For a measurement with an error bar, [a separate calculator](MassPrecision.md#try-a-reading) reports which orders fit and gives examples.

## Two ratios are enough

Call a heaviest mass $`a`$ and the other two $`b,c`$. The first number measures how heavy the largest body is compared with the rest. The second measures how unevenly the other two masses are split.

```math
q=\frac{a}{b+c},\qquad z=\left(\frac{b-c}{b+c}\right)^2.
```

If these two numbers are rational, you can supply them directly. This also works for some irrational mass ratios.

```sh
lake env lean --run MassOrder.lean \
  --ratios 70 1/31
```

```text
70 1/31 18
```

For example, let the two lighter bodies together weigh one unit. Give them masses $`(1+\sqrt{1/31})/2`$ and $`(1-\sqrt{1/31})/2`$. Give the third body mass 70. [Lean proves the result for this input](../ThreeBody/SpatialMassInputsExamples.lean#L71). The square root never has to be rounded.

[The input check](../ThreeBody/SpatialMassInputsValid.lean#L68) accepts exactly the pairs that can come from three positive masses with a heaviest mass listed first.

```math
2q\ge 1,\qquad 0\le z<1,\qquad z\le (2q-1)^2.
```

**A range where the answer is guaranteed.** [Order 18 is exact throughout this closed rectangle](../ThreeBody/SpatialMassInputsRectangle.lean#L64), including irrational inputs.

```math
\frac{275}{4}\le q\le\frac{220}{3},\qquad
\frac{1}{31}\le z\le\frac{5}{153}.
```

If all the values allowed by a mass measurement lie inside this rectangle, uncertainty in those masses cannot change the cutoff. The observer still needs the actual masses to apply the orbit identification theorem.

## How the test works

By order 16, [at most two orbits remain](MoreOrbits.md#what-we-gain-by-weighing-the-bodies) for a fixed list of masses. If there are two, they have different energies. The question is how long the two records can continue to agree.

1. Choose a heaviest mass first. Only this body can be outside the colliding pair in an ambiguous case. [A simple mass bound](Twenty.md#a-test-using-just-the-masses) often gives 16 immediately.
2. Eliminate the unknown collision data. [One polynomial of degree at most ten](../ThreeBody/SpaceFlyoutCoulombImpactKnownPolynomial.lean#L48) leaves at most ten distinct real numbers to consider. These numbers are auxiliary parameters. Each must pass the [physical constraints](../ThreeBody/SpaceFlyoutCoulombImpactKnownPrice.lean#L50) before it can account for an ambiguity.
3. [Additional tests](../ThreeBody/SpaceFlyoutCoulombImpactKnownArithmetic.lean#L53) decide how long a pair can still agree. If no pair survives 16, the answer is 16. A tie at 16 somewhere for those masses also implies a tie through 17 somewhere, so [17 never wins](Reversal.md#can-17-ever-be-the-minimum). A tie through 17, 18 or 19 raises the required order to at least 18, 19 or 20 respectively.

The [criterion for arbitrary real masses](../ThreeBody/SpaceFlyoutCoulombImpactKnownArithmetic.lean#L83) asks for signs at real roots. For rational inputs, the calculator uses [Sturm–Tarski sign sums](../ThreeBody/SpaceSturmQuery.lean#L49) to test the roots together using rational arithmetic. It can [count distinct roots even when a root is repeated](../ThreeBody/SpaceSturmAsk.lean#L51) and [apply several tests to the same root](../ThreeBody/SpaceSturmPanel.lean#L75). Rounding a root would be especially risky for an exact equality.

## Check the proofs

[The mathematical function for three masses](../ThreeBody/SpaceSturmOrder.lean#L54) and [the function for two ratios](../ThreeBody/SpatialMassInputsExamples.lean#L51) have correctness proofs in Lean. [The command-line parser](../MassOrder.lean) and an individual interpreter run are separate pieces of software. For the examples above, Lean also proves the stated answers directly or by a proved range of inputs.

Save this as `Review.lean` in the project root.

```lean
import ThreeBody.SpatialMassInputsExamples
open ThreeBody.Space.RootSigns
open ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries
open Resolution
open Lift.Prescribed
#print Suffices
#print curvature
#print Resolution.offset
#print Locator.candidates
#print Locator.barrierTest
#check Locator.count
#check Locator.rational_test
#check cutoff_eighteen
#check cutoff_nineteen
#check all_cutoffs
#check Lift.Prescribed.at_date
#check Lift.Prescribed.eighteen
#check Lift.Prescribed.all_four
#check sturm_tarski
#check Row.ask_ok
#check Panel.Good.pass
#check Classify.order_ok
#check order_date
#check with_ratios
#check solver
#check units
#check rectangle
#check box_output
#check quadratic_input
#check integer
#check three_four_five
#print axioms Classify.order_ok
#print axioms solver
#print axioms units
#print axioms integer
#print axioms quadratic_input
#print axioms Locator.rational_test
#print axioms all_cutoffs
#print axioms Lift.Prescribed.at_date
#print axioms Lift.Prescribed.all_four
```

```sh
LEAN_NUM_THREADS=2 lake build \
  ThreeBody.SpatialMassInputsExamples
lake env lean Review.lean
lake env leanchecker --fresh \
  ThreeBody.SpatialMassInputsExamples
```

For [two independent checks of the interface and arithmetic](../checks/README.md#the-mass-calculator), run

```sh
python3 -B checks/research/impact_order.py --run
python3 -B checks/research/impact_ratios.py
```

The [first](../checks/research/impact_order.py) compared 51 rational triples with a separate subdivision calculation. It found 29 with cutoff 18 and 22 with cutoff 16. Both calculations use the same underlying collision equations. The [second](../checks/research/impact_ratios.py) checks both input formats, special cases at the boundaries and rejection of malformed or impossible inputs.

[All audited declarations](AuditMassTest.md) · [Why 20 is enough](Twenty.md) · [Time symmetry](Reversal.md) · [Full index](ProofIndex.md)
