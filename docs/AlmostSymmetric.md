# Can a triangle stay almost symmetric forever?

[Project](../README.md) · [Mathematical argument](drafts/near_isosceles.md) · [Run the checks](../checks/README.md#checking-the-almost-symmetric-flyby) · [Original question, page 17](https://arxiv.org/pdf/1412.2263#page=17)

An isosceles triangle has two sides of equal length. Suppose we watch three equal masses moving under gravity, and the triangle they form stays as close as we like to being isosceles, for its entire history. Must the two sides actually be equal?

**A research draft proposes a counterexample.** It uses negative energy and zero angular momentum, as in [Moeckel and Montgomery’s Question 3](References.md#almost-isosceles-motion). One body comes from far away and leaves again. **The question for motions that stay bounded remains open here.** Lean has not checked this argument.

## What does “close” mean?

Imagine two bodies orbiting each other while the third moves far away. Draw the three positions and shrink the drawing until the longest side fits on the page. As the third body travels farther, the pair occupies a smaller fraction of the drawing. The two long sides become nearly equal in proportion, even if their difference in physical units stays appreciable.

The question uses a precise measure of this similarity. A point on the *shape sphere* records the labeled triangle after removing position, rotation and size. The shapes with one particular pair of equal sides form a circle. The proposed motions stay within any chosen tolerance of **one fixed circle** for all past and future time. For each tighter tolerance the proof may choose different starting conditions.

## An example with exact starting data

Place two bodies one unit apart. Start the third exactly halfway between them. Give it a velocity almost perpendicular to the line, with a tiny sideways component. The two outer bodies move together in the opposite direction so the center of mass stays at rest. All three masses and the gravitational constant are one.

In the [explicit example](drafts/near_isosceles.md#explicit-rational-counterexamples), the bodies **start on a line**. The triangle then develops three different side lengths. The draft proposes that the shape stays within **0.00046°** of the chosen circle for all past and future time. That angle measures distance on the shape sphere. The angles at the corners of the physical triangle can vary widely.

<details>
<summary>Exact positions and velocities</summary>

Start the bodies at $`(-1/2,0)`$, $`(1/2,0)`$ and $`(0,0)`$, in that order.

1. Choose $`n=10^6`$. Set $`s=2n/(n^2+1)`$ and $`c=(n^2-1)/(n^2+1)`$. These fractions satisfy $`s^2+c^2=1`$.
2. The third body’s velocity relative to the midpoint of the pair is $`w=\frac{77}{20}(2sc,1-2s^2)`$.
3. Give the three bodies velocities $`-w/3`$, $`-w/3`$ and $`2w/3`$.

Every component is an exact fraction. The energy is $`-71/1200`$ and the total angular momentum is zero.

</details>

**What the computer checks.** Two computations with [different step sizes and precision](../checks/README.md#checking-the-almost-symmetric-flyby) bound the motion through the flyby for a range of tilts that includes this example. The code also checks the constants used in the escape estimates. The [argument for all later times](drafts/near_isosceles.md#the-infinite-tail) has to show that the estimates keep holding as the third body recedes. A symmetry of the initial data relates the past to the future.

## A separate argument for a family of flybys

1. **Start with an exactly symmetric flyby.** A third body passes through the midpoint of the other two with enough speed to escape. The reference motion can include collisions within the remaining pair. The argument uses a change of coordinates and clock to continue the reference through those meetings.
2. **Change the starting conditions slightly.** The draft bounds the motion [while the third body is far away](drafts/near_isosceles.md#keeping-the-shapes-close-in-both-tails). That leaves a finite interval around the flyby. Continuity on this interval would keep nearby trajectories close to the symmetric one.
3. **Keep the bodies apart.** The [last step](drafts/near_isosceles.md#removing-every-binary) estimates the volume of starting conditions that lead to a collision or let the pair’s angular momentum tend to zero. The draft argues that we can avoid both while keeping the energy and total angular momentum fixed.

This argument proposes a whole neighborhood of collision-free motions within those constraints. Each starts with three unequal sides. The pair would stay a positive physical distance apart even while looking almost like a single point in the rescaled drawing.

## What needs checking?

The arithmetic for the [exactly symmetric reference flyby](drafts/near_isosceles.md#an-elementary-escaping-reference) is short. With unit masses and gravitational constant, the reference has energy $`-71/1200`$. At height $`2/3`$ the two lower estimates exceed their targets by $`6533/30800`$ and $`153331/215600`$, respectively.

* For the explicit family, do the [scaled equations](drafts/near_isosceles.md#equations-for-the-finite-certificate) give valid bounds even as the tilt approaches zero? Does the estimate at the last computed step imply escape with a positive minimum separation for every nonzero tilt in the stated range?
* For the argument about an open set, do the bounds hold uniformly in both time directions? Does the volume argument exclude the unwanted starting conditions on the surface of fixed energy and zero angular momentum?
