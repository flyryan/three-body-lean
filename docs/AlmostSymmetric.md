# Can a triangle stay almost symmetric forever?

[Project](../README.md) · [Mathematical argument](drafts/near_isosceles.md) · [Original question, page 17](https://arxiv.org/pdf/1412.2263#page=17)

An isosceles triangle has two sides of equal length. Suppose we watch three equal masses moving under gravity, and the triangle they form stays as close as we like to being isosceles, for its entire history. Must the two sides actually be equal?

**A research draft proposes a counterexample.** It uses negative energy and zero angular momentum, as in [Moeckel and Montgomery’s Question 3](References.md#almost-isosceles-motion). One body comes from far away and leaves again. **The question for motions that stay bounded remains open here.** Lean has not checked this argument.

## What does “close” mean?

Imagine two bodies orbiting each other while the third moves far away. Draw the three positions and shrink the drawing until the longest side fits on the page. As the third body travels farther, the pair occupies a smaller fraction of the drawing. The two long sides become nearly equal in proportion, even if their difference in physical units stays appreciable.

The question uses a precise measure of this similarity. A point on the *shape sphere* records the labeled triangle after removing position, rotation and size. The shapes with one particular pair of equal sides form a circle. The proposed motions stay within any chosen tolerance of **one fixed circle** for all past and future time. For each tighter tolerance the proof may choose different starting conditions.

## How the example would work

1. **Start with an exactly symmetric flyby.** A third body passes through the midpoint of the other two with enough speed to escape. The reference motion can include collisions within the remaining pair. The argument uses a change of coordinates and clock to continue the reference through those meetings.
2. **Change the starting conditions slightly.** The draft bounds the motion [while the third body is far away](drafts/near_isosceles.md#keeping-the-shapes-close-in-both-tails). That leaves a finite interval around the flyby. Continuity on this interval would keep nearby trajectories close to the symmetric one.
3. **Keep the bodies apart.** The [last step](drafts/near_isosceles.md#removing-every-binary) estimates the volume of starting conditions that lead to a collision or let the pair’s angular momentum tend to zero. The draft argues that we can avoid both while keeping the energy and total angular momentum fixed.

The intended result is a whole neighborhood of collision-free motions within those constraints. Each starts with three unequal sides. The pair would stay a positive physical distance apart even while looking almost like a single point in the rescaled drawing.

## What needs checking?

The arithmetic for the [reference flyby](drafts/near_isosceles.md#an-elementary-escaping-reference) is short. With unit masses and gravitational constant, the reference has energy $-71/1200$. At height $2/3$ the two lower estimates exceed their targets by $6533/30800$ and $153331/215600$, respectively.

The main questions are whether the bounds hold uniformly in both time directions and whether the volume argument really excludes the unwanted starting conditions on the surface of fixed energy and zero angular momentum. The arithmetic alone cannot establish either conclusion.
