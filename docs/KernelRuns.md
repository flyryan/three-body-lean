# Two numerical examples checked entirely by Lean’s kernel

[Short forecast](../ThreeBody/SpatialInitialResult.lean#L39) · [Two close passes](../ThreeBody/SpatialFlybyTurns.lean#L48) · [Audit](AuditKernelRuns.md) · [Verification](Verification.md)

A proof that a checker gives reliable answers leaves one practical question. Did the proposed numbers actually pass? In these two examples **Lean’s kernel evaluates the test itself**. The input, the calculation and the conclusion about Newtonian motion all appear in the proof. You can check them without generating any trajectory files.

For a complete example with a short checking time, [the 36–77–85 triangle](RightTriangle.md#reproduction) uses 410 steps in nine generated proof blocks. [Both escape tests](Escape.md) succeed on the same verified state.

For a longer example, [the kernel proof for Burrau’s triangle](Kernel.md) checks 3,896 steps and then proves permanent escape. That example has its own build.

## Where are the three bodies at time 0.1?

Use the [starting state of the seven-pass example](Twelve.md). A, B and C have masses 3, 4 and 5. They begin at the vertices of a right triangle, moving very slowly. The shortest side starts at length 3.

Throughout the first tenth of a time unit, all three pairs stay at least 2.9 units apart. At time 0.1 the following [rational vectors](../ThreeBody/SpatialInitialResult.lean#L16) bound the answer. For each body, the actual position differs from the listed vector by less than $`1/3000`$ in three-dimensional distance. The velocity error is less than $`1/400`$.

| Body | Position estimate | Velocity estimate |
| --- | --- | --- |
| A | (9995201/10000000, 1199119/400000, 1/10000) | (−9599/1000000, −881/20000, 1/1000) |
| B | (−718870427/360000000, −6247/6250, −1/5000) | (2259173/36000000, 6/625, −1/500) |
| C | (449/450, −3197/3200, 1/10000) | (−2/45, 3/160, 1/1000) |

The proposed curves are [quadratic polynomials](../ThreeBody/SpatialInitialCheck.lean#L14). The checker bounds the difference between their acceleration and the force of gravity as the bodies move. The [kernel computation](../ThreeBody/SpatialInitialCheck.lean#L25) checks the numbers. The [physical theorem](../ThreeBody/SpatialInitialResult.lean#L39) proves the bounds for the unique motion from the given start.

## Can we count two different encounters?

Take the same masses and gravity constant 1. Give A a large speed in the positive x direction. Put B just off its path in the y direction and C farther along, offset in the z direction. Gravity acts on all three.

| Body | Initial position | Initial velocity |
| --- | --- | --- |
| A | (−0.45, 0, 0) | (100000, 0, 0) |
| B | (0, 0.575, 0) | (0, 0, 0) |
| C | (0.8, 0, 0.575) | (0, 0, 0) |

Call one millionth of a time unit a tick. During the first 17 ticks, the times when any pair is closer than 0.6 form exactly two separate intervals. There are exactly two local minima below 0.6.

| Pair | Time of closest approach in ticks | Minimum distance |
| --- | --- | --- |
| A–B | Between 4.48 and 4.52 | Between 0.565 and 0.585 |
| A–C | Between 12.48 and 12.52 | Between 0.565 and 0.585 |

The endpoints of these bounds are excluded. All pair distances stay at least 0.45 over the whole interval. The [test](../ThreeBody/SpatialTwoFlybys.lean#L15) uses a straight line for each proposed step and allows for the bending caused by gravity. The true trajectory need not follow any of those lines exactly.

The [kernel checks all 17 steps](../ThreeBody/SpatialFlybyCheck.lean#L16). The [conclusion](../ThreeBody/SpatialFlybyTurns.lean#L48) states what happens to the bodies without asking the reader to assume the checker succeeded. The kernel also verifies rejection of [ten changes to the encounter list and four changes to the physical data](../ThreeBody/SpatialFlybyControls.lean#L15).

## How to reproduce the proofs

From a checkout with the [pinned dependencies installed](Verification.md#run-from-source), build the three targets below.

```sh
lake build ThreeBody.SpatialInitialResult ThreeBody.SpatialFlybyTurns ThreeBody.SpatialFlybyControls
```

The declarations using `decide +kernel` reduce exact calculations inside the proof checker. The repository’s `./verify.sh` also replays these modules. See [all thirteen audited statements](AuditKernelRuns.md).

The short forecast covers just the start of the [seven-pass trajectory](Encounters.md). The two-pass example uses different initial conditions chosen to make the arithmetic small. For the full 478-step calculation, the kernel checks the theorem about successful runs and the Lean program evaluates the numerical file.
