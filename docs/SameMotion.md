# Do the three distances determine the actual motion?

[Identification theorem](../ThreeBody/SpatialCongruenceException.lean#L22) · [Two possibilities after two derivatives](../ThreeBody/SpatialCongruenceOrbit.lean#L72) · [Run the test](#count-the-possibilities-in-lean) · [Audit](AuditSameMotion.md)

Imagine watching a triangle of three moving stars. You see a graph of the length of each side. You cannot see where the stars are in space or which way the triangle is turning.

**If the sides ever differ in length, the graphs determine the whole motion up to a single change of reference frame.** This includes a fixed rotation or reflection, a shift of origin and a common constant velocity. One choice must work for every time and all three bodies, through every two-body collision.

If the triangle stays equilateral, the graphs can hide the direction of rotation. In that case there can be two distinct motions. [An exact criterion](#when-are-there-two-motions) tells whether the second one is genuinely different.

## What has to be known?

Start with three distinct positions and arbitrary velocities in space. Keep the labels, the three positive masses and the positive gravitational constant fixed. Measure ordinary distances between point masses under Newtonian gravity. Use the [specified continuation](Spatial.md) at two-body collisions. Stop at any triple collision.

| Initial information for all three pairs | What it determines |
|---|---|
| Distance, rate of change and second derivative | [At most two possible motions](../ThreeBody/SpatialCongruenceOrbit.lean#L72) |
| Also the third derivative, for two planar launches | [All three distance graphs](../ThreeBody/SpatialCongruenceThird.lean#L67) |
| Through the fifth derivative, for any spatial launch | [All three graphs and the exact ambiguity in the motion](../ThreeBody/SpatialCongruenceException.lean#L22) |

The first row can leave two launches whose later distances differ. [The sharp examples](SideRecord.md) show how long they can agree. Even the motions’ lifetimes are determined when all three graphs agree.

An [equivalent motion](../ThreeBody/SpatialCongruenceOrbit.lean#L23) has positions related by

```math
q'_i(t)=R q_i(t)+x+t y.
```

Here $`R`$ is a fixed orthogonal map and $`x,y`$ are fixed vectors. We allow reflections. We preserve the body labels and the direction of time. A different rotation at every instant would erase information that this theorem recovers.

## When are there two motions?

Write $`U=B-A`$, $`V=C-B`$ and $`W=A-C`$ for the directed edges. For each edge write down three numbers, using AB as an example.

```math
\begin{aligned}s_U&=|U|^2,\\h_U&=U\cdot\dot U,\\v_U&=|\dot U|^2.\end{aligned}
```

The row gives squared length, half the rate of change of squared length and squared relative speed. All nine numbers follow from the distances and their first two derivatives when the masses and gravity are fixed. The [derivative calculation](SideRecord.md#where-the-three-extra-derivatives-enter) explains how.

The last scalar is

```math
d=U\cdot\dot V-\dot U\cdot V.
```

[There is a second motion with exactly the same three graphs](../ThreeBody/SpatialCongruenceException.lean#L52) if and only if

1. All three rows in this launch are equal, and
2. $`d\ne0`$.

The first condition makes the triangle [stay equilateral](../ThreeBody/SpatialSideUniform.lean#L61). To [construct the other motion](../ThreeBody/SpatialCongruenceException.lean#L38), keep the starting positions and replace the velocity of every body by

```math
v_i^*=2(h_U/s_U)q_i-v_i.
```

This preserves the radial expansion between the bodies and reverses the turn. It [negates the signed scalar](../ThreeBody/SpatialCongruenceMirror.lean#L40) without changing the nine numbers. If $`d=0`$ the construction gives an equivalent launch.

## Why two is the most we can get

Take the four vectors $`U,V,\dot U,\dot V`$. Their pairwise dot products form a four-by-four Gram matrix. The use of this matrix to describe the reduced motion is classical. See [Chenciner, Section 2.2](https://arxiv.org/pdf/1111.1334#page=7). [Equal Gram matrices](../ThreeBody/SpatialCongruenceRigid.lean#L58) give exactly the same initial data up to a change of frame.

With the nine readings fixed, [the matrix depends linearly on the remaining scalar plus a constant](../ThreeBody/SpatialCongruenceDots.lean#L34). Changing $`d`$ by $`2t`$ adds

```math
t\begin{pmatrix}0&0&0&1\\0&0&-1&0\\0&-1&0&0\\1&0&0&0\end{pmatrix}.
```

Suppose three different values of $`d`$ were possible. At the middle value, four vectors in space satisfy a nontrivial linear relation. Use those same coefficients to combine the vectors at all three values.

The squared length of this combination is [an affine function of the scalar](../ThreeBody/SpatialCongruenceRank.lean#L51). It is zero at the middle and nonnegative at both ends, so it must vanish at both ends too. That gives a common null vector of the two endpoint matrices. Their difference is invertible, a [contradiction](../ThreeBody/SpatialCongruenceTwo.lean#L23).

## Why the plane is different

A [planar launch](../ThreeBody/SpatialCongruencePlane.lean) has its relative positions and velocities in a common vector plane. The two launches can be in different planes. The third derivative [suffices for every such comparison](../ThreeBody/SpatialCongruenceThird.lean#L67), even at an equilateral start.

The only extra step is the equilateral case. There each squared length is a common $`s>0`$. Projecting the velocity on the two position edges gives [three identities](../ThreeBody/SpatialCongruenceEqual.lean#L65), one of which is

```math
3s v_U=3h_U^2+(h_W-h_V-d)^2.
```

Suppose two planar launches have the same rows and different values of $`d`$. Subtract the corresponding identities in the two launches. Adding these three differences gives equal squares for the two signed values. Each difference then forces equality of two of the $`h`$ entries. Going back to the identities shows that the three squared speeds agree as well. This is exactly the [permanent equilateral case](../ThreeBody/SpatialCongruenceThird.lean#L20).

[Order two can fail](../ThreeBody/SpatialCongruencePlanar.lean#L41). Put the three bodies at (0, 0), (1, 0) and (0, 2) in a plane. Give them velocities (0, 0), (0, 1) and (−2, 0). Now reverse all the velocities. The distances agree through order two and separate at order three for any choice of positive masses and gravity.

## If the masses are unknown

For a triangle of positive area with at least two unequal sides and known gravity, the proof combines with [the weighing formula](SixReadings.md).

* **At rest**, [six exact numbers](../ThreeBody/SpatialCongruenceRelease.lean#L37) determine both the labelled masses and the entire motion up to the same change of frame. Use the lengths and their second derivatives.
* **Already moving**, [fifteen numbers suffice](../ThreeBody/SpatialCongruenceFifteen.lean#L54). Take the three lengths and their derivatives through order three, plus the three relative speeds. A relative speed is the norm of a velocity difference. This is a sufficient count. The proof leaves its optimality open.

This is uniqueness from exact data. It gives no estimate of how far two trajectories can drift apart if the data differ slightly.

## A different ambiguity for a single size graph

For an observer who measures **only the moment of inertia**, even a complete graph can hide a change of mass scale if gravity is unknown. Double every distance and velocity, divide every mass by four and multiply gravity by 32. The system’s moment of inertia stays exactly the same at every time.

More generally [any positive length factor](../ThreeBody/SpatialCongruenceScaleFlight.lean#L73) $`s`$ works. Masses scale by $`s^{-2}`$ and gravity by $`s^5`$. Time stays fixed. [Every positive choice of gravity](../ThreeBody/SpatialCongruenceSignal.lean#L32) is possible, with the same lifetime and size record. This also explains the scale factor in the [two-contact result](ImpactRecord.md#what-the-general-theorem-requires).

For a [linearly escaping spectator and a bounded pair that collide arbitrarily late](OneGraph.md), one size graph alone fixes the motion up to this scale, a permutation and a single change of frame. The partners can have unequal masses.

[Compare rational starting data in Lean](OrbitTest.md#run-the-examples) to decide equivalence with these freedoms. The examples include a relabelled and rescaled launch, a perturbed velocity and two different motions with identical distance graphs.

## Count the possibilities in Lean

Run `lake build ThreeBody.SpatialCongruenceCount`. Save this as `Inspect.lean` in the repository root and run `lake env lean Inspect.lean`.

```lean
import ThreeBody.SpatialCongruenceCount
open ThreeBody.Space.Congruence
open ThreeBody.Space.Sides.Exact

#print Together
#print Planar
#check at_most_two
#check planar_three
#check planar_sharp
#check resolution
#check ambiguous_iff
#check six_identify
#check fifteen
#check Scale.ambiguity
#print axioms at_most_two
#print axioms resolution
#print axioms Count.checked
#eval Count.run regular turn
#eval Count.run regular 0
#eval Count.run regular left
#eval Count.run right rightPlus
#eval Count.run 0 0
```

The [rational program](../ThreeBody/SpatialCongruenceCount.lean#L46) takes positions and velocities of a single launch. Its [correctness theorem](../ThreeBody/SpatialCongruenceCount.lean#L53) and the two-motion bound give the following interpretation.

* `2` means there is a second inequivalent motion with the same three graphs.
* `1` means every such motion is equivalent to the supplied launch.
* `0` flags coincident starting positions.

The five examples give `2, 1, 1, 1, 0` in order. These are counts for the complete record. For the first order at which a particular pair of launches differs, use [the comparison program](SideRecord.md#run-the-test-in-lean).

## Independent symbolic check

Run `python3.12 -B checks/research/distance_derivatives.py` with [SymPy 1.14](../checks/requirements.txt). The [script](../checks/research/distance_derivatives.py) differentiates the Cartesian equations directly with symbolic positive masses and gravity. It checks the first differences at orders three, four and five independently of the reduction to ten scalars.

In the [hardest example](SideRecord.md#why-four-can-fail), subtract the second launch’s distances from the first launch’s. The vector of fifth derivatives in the order AB, BC, CA is

```math
\frac{27G}{2}\,(m_C,0,-m_B).
```

Lean proves that the first difference occurs at order five. The displayed formula for its magnitude comes from the separate symbolic calculation.
