# When a program supplies the starting velocities

[Physical result](../ThreeBody/SpatialShearDecision.lean#L56) · [Undecidability](../ThreeBody/SpatialShearHalting.lean#L65) · [Exact fractions](../ThreeBody/SpatialShearExplicit.lean#L42) · [Lean audit](AuditVelocitySphere.md)

**Every starting velocity in this example is rational.** Given the actual fractions, a single integer test decides whether two bodies will collide. Given a program that supplies the velocities to any requested accuracy, no algorithm can always answer correctly and finish. This holds even if we can read the program, even if its estimates eventually become exact, and even if we only ask about the next 13 time units.

The distinction matters because an approximation can be accurate to a million decimal places and still leave open whether one component is exactly zero.

The same input issue occurs for [a meeting of all three bodies before time one](NearCollapse.md). There, a family of nearly collapsing triangles also gives an explicit relation between velocity error and how close all three bodies come.

## What the program supplies

Use [the three starting positions on a line](VelocitySphere.md#what-stays-fixed). Fix $`j=1`$ for a negative energy example, or $`j=2`$ for positive energy. Keep that choice throughout. Every input and every approximation has the same energy, linear and angular momenta and initial rate of expansion, with $`p=j`$ in that example. All these motions have a complete future and an escaping body.

For any program $`c`$ on input zero, [define a number](../ThreeBody/SpatialNamesValues.lean#L24) $`s`$. If the program never halts, set $`s=0`$. Otherwise let $`k`$ be the first bound at which [Lean’s bounded evaluator](../ThreeBody/SpatialNamesCode.lean#L41) sees it halt and set $`s=2^{-(k+1)}`$. Choose the relative velocity of C and B on a circle of the [velocity sphere](VelocitySphere.md#which-velocities-work),

```math
\begin{gathered}x=\frac{2736j}{1403569}\frac{s^2 X+sY}{1+s^2},\\ X=(1,0,0),\quad Y=(0,1,0).\end{gathered}
```

We can approximate this without deciding whether the program eventually halts. For a request at precision $`n`$, use the first successful bound below $`n`$ if there is one. Otherwise use zero for $`s`$. Write this estimate as $`m/d`$, with $`d=2^n`$. The [output consists of four integers](../ThreeBody/SpatialShearPackets.lean#L45) $`(j,A,B,D)`$, with

```math
\begin{gathered}A=2736jm^2,\quad B=2736jmd,\\ D=1403569(d^2+m^2).\end{gathered}
```

Set $`x=(AX+BY)/D`$ and use the [three velocity formulas](../ThreeBody/SpatialShearShell.lean#L52). Here A and B in the packet are integer numerators. Lean checks that

* [the calculation always finishes](../ThreeBody/SpatialShearPackets.lean#L70) by primitive recursion,
* [the maximum error among the three velocity vectors](../ThreeBody/SpatialShearDecode.lean#L64) is at most $`2^{-n}`$ and each estimate satisfies the exact constraints,
* [the decoded estimates eventually equal the true velocities](../ThreeBody/SpatialShearSettles.lean#L42) and [a finite exact packet exists](../ThreeBody/SpatialShearSettles.lean#L67).

## Why the answer can remain out of reach

| What the program does on input zero | Relative velocity | Future of B and C |
| --- | --- | --- |
| Runs forever | Zero | Collide in every open interval $`(T,T+13)`$ for $`T\ge 0`$ |
| Halts | A nonzero sideways component | Never collide, however long it took the program to halt |

[Lean proves both directions](../ThreeBody/SpatialShearDecision.lean#L56). A classifier for contact in even one such [fixed interval](../ThreeBody/SpatialShearHalting.lean#L76) would decide the halting problem. The same applies to ever colliding or colliding infinitely often.

For this family, we can recognize **no collision** by waiting for the program to halt. In every collision-free case this finishes. [No corresponding procedure](../ThreeBody/SpatialShearHalting.lean#L65) can finish on exactly the cases with a collision.

There is a related limit on predicting how close the pair can get. Suppose a program always finishes and returns an integer $`b`$. We only require that for collision-free inputs the distance eventually stays at least $`2^{-b}`$. [No such program exists](../ThreeBody/SpatialShearReserve.lean#L67), even with no accuracy requirement on its answers for colliding inputs. The requirement that it finish on **all** inputs matters.

## What if the actual fractions are given?

For a valid exact packet at this level with $`D>0`$, [test whether the numerator B is zero](../ThreeBody/SpatialShearExplicit.lean#L42). That settles both contact and repeated contact. The promise that the estimates eventually become exact gives [no computable rule for choosing an exact estimate](../ThreeBody/SpatialShearExplicit.lean#L60) for every input program.

The halting question enters through how the starting data are supplied. This construction gives no evidence that three gravitating bodies can simulate an arbitrary computer. The decision problem for arbitrary explicit rational starts remains separate. [A simpler example](Names.md) uses just one input speed and allows the energy to change.

## Check in Lean

After the [library build](Verification.md), save this as `Check.lean` and run `lake env lean Check.lean`.

```lean
import ThreeBody.SpatialShearExplicit
open ThreeBody.Space.Tidal
open Shear.Example.Program
#check primitive
#check accuracy
#check settles
#check rational
#check physical
#check limits
#check no_classifier
#check no_budget
#check explicit
#check no_cutoff
#print axioms limits
#print axioms no_classifier
#print axioms no_budget
```
