# Weighing three bodies at the instant of release

[Theorem](../ThreeBody/SpatialWeighSix.lean#L68) · [Which readings are possible?](../ThreeBody/SpatialWeighPhysical.lean#L68) · [Run the solver](#run-the-solver-in-lean) · [Audit](AuditSixReadings.md)

Imagine three bodies held still at the corners of a triangle. Let go. You can measure the length of each side and how fast each length starts to accelerate. Can you work out the mass at each corner?

**Yes, if the corners are out of line and at least two sides differ in length.** With the gravitational constant known, these six exact numbers determine the three masses. This works for a narrow triangle, an obtuse triangle and one with two equal sides. We never need the total mass.

## What the six readings mean

Call the bodies A, B and C. Keep track of which distance belongs to which pair. The inputs are

* Three lengths in the order AB, BC, CA.
* The [second time derivatives of those lengths](../ThreeBody/SpatialWeighSix.lean#L17) in the same order, in ordinary physical time.

At release each length has zero first derivative. Its second derivative tells how quickly the two bodies start to approach or separate along that side. A negative value means the distance starts to decrease.

For [Burrau’s triangle](Burrau.md) these are the inputs.

| Pair | Length | Second derivative |
|---|---:|---:|
| AB | 5 | −259/300 |
| BC | 3 | −134/125 |
| CA | 4 | −157/250 |

The answer, with gravity set to one, is **3 at A, 4 at B and 5 at C**. Those numbers happen to be the opposite side lengths. The solver makes no assumption that this is so. [Lean derives the readings](../ThreeBody/SpatialWeighRelease.lean#L46) from the actual initial conditions and [proves the converse](../ThreeBody/SpatialWeighExamples.lean#L39) for every compatible motion.

[Those same six numbers identify the whole motion](SameMotion.md#if-the-masses-are-unknown) up to a fixed change of reference frame. This includes the fate of the three bodies, although the cost of calculating that fate is a separate question.

The [second right triangle](RightTriangle.md) gives 36, 77 and 85 in body order. The [forward](../ThreeBody/SpatialWeighRelease.lean#L51) and [inverse](../ThreeBody/SpatialWeighExamples.lean#L45) calculations are also checked.

## What is unique?

With gravity $`G`$ unspecified, the observations determine the three products $`Gm_A,Gm_B,Gm_C`$. Changing all the masses by one factor and dividing gravity by that factor gives the same equations of motion.

For any fixed positive value of $`G`$, [the test for a physical solution](../ThreeBody/SpatialWeighPhysical.lean#L42) is simple. Solve the linear system below. A release from rest with these six readings exists exactly when all three answers are positive. In that case the **masses** are unique. You can still place the triangle anywhere and turn it in space.

The [question about a single size record](Weigh.md) uses a different observation. There the observer can follow the whole graph of the system’s moment of inertia and knows the total mass. Here each distance is available separately at release. The result gives no tolerance for measurement errors. Near a straight line or an equilateral triangle the determinant can be very small.

## Where the linear equations come from

Let $`U,V,W`$ be the directed edges AB, BC, CA. Write $`A,B,C`$ for their **squared lengths** in this calculation. Put $`x=A^{-3/2}`$ and define $`y,z`$ by cycling the sides. The unknowns, ordered by the opposite body, are

```math
\begin{aligned}i&=Gm_C,\quad j=Gm_A,\quad k=Gm_B,\\T&=i+j+k.\end{aligned}
```

The [first measurement equation](../ThreeBody/SpatialWeighInverse.lean#L25) and its two cyclic companions follow by projecting the relative acceleration onto each edge. For AB define

```math
\begin{aligned}a&=Ax-\tfrac12(A+B-C)y\\  &\quad-\tfrac12(A+C-B)z,\\ p&=U\cdot\ddot U=a i-AxT.\end{aligned}
```

At rest, $`p`$ is just the length of AB times its second derivative. Cycle the sides to obtain $`b,c`$ and the two other right-hand sides. We now have three equations in the three unknowns $`i,j,k`$.

The proof has to rule out a hidden dependence between the equations. [An algebraic identity](../ThreeBody/SpatialWeighMatrix.lean#L26) factors the determinant $`D`$ as

```math
\begin{aligned}8D&=\left[4AB-(C-A-B)^2\right]P,\\ P&=\sum_{\rm cyc}z(A+B-C)(x-y)^2.\end{aligned}
```

The first factor is 16 times the square of the triangle’s area. A term in the sum can be negative for an obtuse triangle. To see why the sum remains positive, relabel the sides temporarily so $`A\ge B\ge C`$ and thus $`x\le y\le z`$. [Rearrange the sum](../ThreeBody/SpatialWeighOrdered.lean#L34) as

```math
\begin{aligned}P={}&z(A+B-C)(x-y)^2\\  &+2Cx(y-z)^2\\  &+(C+A-B)(y-x)(z^2-xy).\end{aligned}
```

Now all three terms are nonnegative. If the lengths differ, one of the first two is positive. This proves [invertibility](../ThreeBody/SpatialWeighRank.lean#L44). It also explains the two exceptional geometries of the six-reading test. On a line the area vanishes. In an equilateral triangle all three inverse cubes are equal. A zero determinant leaves a direction in which the masses can vary while preserving the six readings.

## Bodies already in motion

[The moving version](../ThreeBody/SpatialWeighLaunch.lean#L24) takes nine numbers. Use the same lengths, the second derivatives of their **squares**, and the three relative speeds. For example, replace the input for AB by

```math
p=\tfrac12 A''-\|\dot U\|^2.
```

The speed here is the norm of the difference of the two velocity vectors. A rotating pair can have a large relative speed while the distance between them stays constant. For this reason, a reading of the rate of change of distance alone cannot supply the speed in this formula.

## Run the solver in Lean

From the repository root run `lake build ThreeBody.SpatialWeighRelease`. Save this as `Inspect.lean` and run `lake env lean Inspect.lean`.

```lean
import ThreeBody.SpatialWeighRelease
open ThreeBody.Space.Weighing
open ThreeBody.Space.Weighing.Rational
#print Acceleration
#print Fits
#print Rational.Verdict
#check parameters
#check six
#check six_formula
#check possible
#check Rational.sound
#check Rational.burrau
#check Rational.pythagoras
#print axioms Rational.sound
#print axioms Rational.all_first
#print axioms Rational.all_second
#eval run (5,3,4) (-259/300,-134/125,-157/250)
#eval run second secondRate
#eval run (5,3,4) (0,0,0)
#eval run (3,3,3) (0,0,0)
```

The [program](../ThreeBody/SpatialWeighSolve.lean#L39) uses rational arithmetic. [Lean verifies its answer](../ThreeBody/SpatialWeighSolve.lean#L52) against the existence and uniqueness of masses in the physical problem.

| Call | Result | Meaning |
|---|---|---|
| 1 | `solved (3, 4, 5)` | Three products $`Gm`$ in body order |
| 2 | `solved (36, 77, 85)` | The second right triangle |
| 3 | `impossible` | No positive masses give all three zero accelerations here |
| 4 | `outside` | The three equal sides are outside this test |

The last answer also applies to a collinear configuration, a nonpositive length or lengths that cannot form a triangle. It makes no claim about whether a physical release is possible.
