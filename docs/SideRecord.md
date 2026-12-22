# Five derivatives determine all three distance histories

[Lean theorem](../ThreeBody/SpatialSideFive.lean#L37) · [Why four can fail](../ThreeBody/SpatialSideSharp.lean#L48) · [Executable test](#run-the-test-in-lean) · [Audit](AuditSideRecord.md)

Two triangles start with identical side lengths. Every side is changing at exactly the same rate in both triangles. How many more measurements would settle whether the lengths will ever differ?

**Measure each length and its first five time derivatives at the start. If all 18 numbers match, the lengths match for the whole motion.** This includes every two-body collision. The motions also last for the same interval, in both directions of time.

Often it takes fewer measurements. An exact example shows why the fifth derivative matters in space. The two launches agree through the fourth derivative of every side, yet their distances start to differ immediately.

The [prescribed-rate paper](../papers/prescribed/Prescribed.pdf) gives the exact least order at each feasible placement and set of rates. Its [separate proof](../papers/prescribed/README.md) constructs witnesses that remain separated for all real time.

In a plane [three derivatives always suffice](SameMotion.md#why-the-plane-is-different). In space, the three distance graphs [determine the actual motion up to a change of frame](SameMotion.md), except for the sense of rotation of a triangle that stays equilateral.

## The precise result

Use three labelled positive masses in three-dimensional space, with the same mass at each label and the same positive gravitational constant in the two experiments. Positions and velocities may differ. The three bodies start apart. Each motion solves Newton’s equations with the [same continuation rule](Spatial.md) at binary collisions. Stop at any triple collision.

For each of the three pairs AB, BC and CA compare the [actual distance and its derivatives](../ThreeBody/SpatialSideRecord.lean#L26) with respect to ordinary time. The order counts the highest derivative included, with order zero for the length itself.

| Starting geometry | Sufficient order | An example needing it |
|---|---:|---|
| [At least two sides differ in length](../ThreeBody/SpatialSideFive.lean#L50) | 3 | [Right triangle](../ThreeBody/SpatialSideExamples.lean#L39) |
| [Equilateral with unequal rates](../ThreeBody/SpatialSideFive.lean#L57) of change of length | 4 | [Changing shape](../ThreeBody/SpatialSideExamples.lean#L42) |
| [All starting positions and velocities](../ThreeBody/SpatialSideFive.lean#L37) with the bodies apart | 5 | [Agreement through order four](../ThreeBody/SpatialSideExamples.lean#L45) |

Each bound works even if we do not know in advance how many encounters there will be. The conclusion is an [equivalence](../ThreeBody/SpatialSideRecord.lean#L21). The maximal time intervals must be the same, and the three lengths must agree at **every** time in them. That also identifies the colliding pair at each binary collision. The lengths cannot give the location or velocity of the whole system in space.

## Why four can fail

Take the following [exact starting data](../ThreeBody/SpatialSideExample.lean#L22) in Cartesian coordinates. Both launches use the positions in the first column. Choose **any** common positive masses and gravity.

| Body | Position | Velocity 1 | Velocity 2 |
|---|---|---|---|
| A | (1, 0, 0) | (1, 2, 0) | (1, 0, 2) |
| B | (0, 1, 0) | (−1, 0, 1) | (1, 0, −1) |
| C | (0, 0, 1) | (1, −1, 0) | (−1, 1, 0) |

At launch all three sides have length $`\sqrt 2`$ and zero initial rate of change. In each launch the squared relative speeds are 9, 6 and 9, in the order AB, BC, CA.

The motion initially combines a turn with a velocity perpendicular to the triangle at A. Reverse the turn and leave that extra velocity alone. The first four derivatives of every distance stay the same. [Lean proves a difference at order five](../ThreeBody/SpatialSideSharp.lean#L35) and [rules out agreement at arbitrarily close times](../ThreeBody/SpatialSideIsolated.lean#L52).

A [separate symbolic calculation](SameMotion.md#independent-symbolic-check) gives the exact fifth-derivative difference for each side.

## How to compare two launches without simulating them

Take the directed edges $`U=B-A`$, $`V=C-B`$ and $`W=A-C`$. A dot over an edge means the relative velocity. For each edge prepare one row of three numbers, for example

```math
\begin{aligned}s_U&=U\cdot U,\\ h_U&=U\cdot\dot U,\\ v_U&=\dot U\cdot\dot U.\end{aligned}
```

The tenth number measures a difference of cross terms.

```math
d=U\cdot\dot V-\dot U\cdot V.
```

[The comparison](../ThreeBody/SpatialSideInputs.lean#L61) has two steps.

1. Compare the nine row entries between launches. If any differ, the distance records differ by order two at the latest.
2. If the rows match between launches, compare $`d`$. Equal values give identical histories. Different values give identical histories **exactly when all three rows inside a single launch are equal to one another**. That exception [means the triangle stays equilateral](../ThreeBody/SpatialSideUniform.lean#L61) for its whole lifetime.

In the example $`d=-6`$ and $`d=6`$. The rows match between launches, but the row for BC differs from the two others.

A related [mass-recovery test](SixReadings.md) asks what we can learn when the masses are unknown. At rest the lengths and their second derivatives determine the labelled masses for a triangle of positive area with at least two unequal sides and known gravity.

There is no mass in this computation. If two launches agree for one set of masses and gravity, [the same two launches will agree](../ThreeBody/SpatialSideIsolated.lean#L60) for every other common choice. Changing the masses can, of course, change the graph both launches follow.

## When do the edge acceleration matrices commute?

Write the two [relative accelerations](../ThreeBody/GapCommutation.lean#L34) as
$`(U'',V'')^{\mathsf T}=K(U,V)^{\mathsf T}`$ with scalar matrix entries.
At each of two collision-free configurations form the pair
$`(\|U\|^{-3}-\|W\|^{-3},\ \|V\|^{-3}-\|W\|^{-3})`$.
For the same masses and gravity, [the two matrices commute](../ThreeBody/GapCommutation.lean#L44)
exactly when these pairs have zero determinant. For instance, an equilateral
configuration gives the zero pair and commutes with every configuration.
The test concerns the second-order equations; it does not give a time evolution formula.

## Where the three extra derivatives enter

[Lagrange’s ten quantities](https://perso.imcce.fr/alain-albouy/Albouy_Nankai09_2004.pdf#page=3) describe how lengths and relative velocities change. The equations are classical. [Moeckel’s discussion in Section 2](https://www-users.cse.umn.edu/~rmoeckel/research/Saari3BP7.pdf#page=4) gives another presentation. For a related inverse problem using the curve of shapes when angular momentum vanishes, see [Hsiang and Straume](https://arxiv.org/abs/math-ph/0609076).

Here is the step that gives the derivative count. Put $`\lambda_U=\|U\|^{-3}`$ and similarly for the other two edges. Newton’s equation for $`U`$ takes the form

```math
\begin{aligned}\ddot U&=\alpha U+\beta V,\\ \beta&=Gm_C(\lambda_V-\lambda_W).\end{aligned}
```

Both coefficients depend only on lengths and the fixed physical parameters. The scalar product $`L=U\cdot V=(s_W-s_U-s_V)/2`$ is also known from lengths. Differentiating the row gives

```math
\begin{aligned}s_U'&=2h_U,\\ h_U'&=v_U+\alpha s_U+\beta L,\\ v_U'&=2\alpha h_U+\beta(L'-d).\end{aligned}
```

We get the same formulas by cycling the three edges. The first two equations [recover the row](../ThreeBody/SpatialSideVelocity.lean) through the second derivative of squared length. At a positive length, comparing ordinary lengths or squared lengths through any given order is [equivalent](../ThreeBody/SpatialSideRecord.lean).

The third equation explains the delay. When the two other sides are different, $`\beta\ne0`$ and the third derivative detects any difference in $`d`$. At an equilateral start all three coefficients of this kind vanish. Their first derivatives may reveal the difference one step later, or their second derivatives a step after that.

[The exact calculation](../ThreeBody/SpatialSideDecision.lean#L34) proves that when the two signed values differ but all nine row entries match, agreement between the launches through order $`n+3`$ is equivalent to agreement **among the three sides of the first triangle** through order $`n`$. If all three agree through order two, [the rows stay equal](../ThreeBody/SpatialSideRound.lean) and the delay lasts forever.

Finally, [the continuation proof](../ThreeBody/SpatialSideMaximal.lean#L26) carries local agreement through every binary collision and compares both ends of the lifetime. Agreement at distinct times approaching any shared interior time [already suffices](../ThreeBody/SpatialSideIsolated.lean#L37), even if the limit is a collision.

## Run the test in Lean

Run `lake build ThreeBody.SpatialSideIsolated` from the repository root. Save the following as `Inspect.lean` and run `lake env lean Inspect.lean`.

```lean
import ThreeBody.SpatialSideIsolated
open ThreeBody.Space.Sides
open ThreeBody.Space.Sides.Exact

#print Verdict
#check five
#check three
#check four
#check Example.necessary
#check inputs
#check uniform_iff
#check Exact.complete
#check Exact.run_ok
#print axioms Exact.correct
#print axioms Exact.test_five
#eval run right rightPlus right rightMinus
#eval run regular opening regular closing
#eval run regular left regular rightward
#eval run regular turn regular (-turn)
#eval run 0 0 regular 0
```

The [program](../ThreeBody/SpatialSideCompare.lean#L50) takes four triples of rational vectors, the first launch’s positions and velocities followed by the second launch’s positions and velocities. The [correctness theorem](../ThreeBody/SpatialSideCompare.lean#L54) uses the same gravitational parameters in both systems.

* The first three calls return `some 3`, `some 4` and `some 5` inside `Except.ok`. Each number is the **first** order at which any distance differs.
* The fourth returns `none` inside `Except.ok`. The triangles turn in opposite senses and their lengths agree for the whole motion.
* The last returns an error because two or more initial positions coincide.

This compares exact physical inputs. It gives neither a tolerance for noisy measurements nor a shortcut for computing the distance at a specified later time. The [theorem for a single overall size measurement](FiniteRecord.md) has a different scope. It permits unequal systems and leaves the derivative order unspecified.
