# Repeating orbits when total angular momentum is zero

[Project](../README.md) · [Technical argument](drafts/zero_momentum_words.md) · [Repeat the checks](../checks/README.md#orbits-and-lineups)

Each time three labeled bodies line up, record the label of the middle body. For a repeating motion you can read the list in a circle, starting anywhere.

Two questions about the list give different research problems. Do we need every recorded label, or just the pattern that remains after canceling identical neighbors in pairs? For example, the six crossings 1 2 2 1 3 2 reduce to 3 2. First erase the adjacent 2s, then the two 1s that become neighbors. The same rule applies across the end and beginning of a repeating list.

## A question about the reduced pattern

[Moeckel and Montgomery, Section 3, Question 1](https://arxiv.org/pdf/1412.2263#page=16) asks whether their result for small nonzero angular momentum also holds at exactly zero. The bodies can still move around one another even when their contributions to the total angular momentum cancel.

[Draft BA](drafts/zero_momentum_words.md) proposes a positive answer for equal or sufficiently similar positive masses in a plane at negative energy. Each class of loops, after ignoring translation and a common rotation, would have a collision-free representative. At the end of a period the positions and velocities can have rotated together. A reduced pattern includes the choice of which side of the lineup the triangle starts on. Extra crossings that cancel are allowed.

Two programs check the same connecting motion in different coordinates. [One](../checks/research/verify_zero_spin.py) works with shape variables on the limiting surface for collapse. [The other](../checks/research/audit_zero_spin.py) uses physical relative coordinates and a separate error calculation. The remaining mathematical question is whether the construction can join these passages into every required closed orbit, with positive distances between the bodies throughout.

## Three related claims

| What is prescribed? | What the draft proposes |
| --- | --- |
| [Every crossing, including repetitions](drafts/word_clearance.md) | For two specific systems with angular momentum 2/5, every sequence in both time directions occurs with each pair more than 0.166 units apart. The starting positions can vary. |
| [A loop of the three labeled bodies in a fixed frame](drafts/full_braids.md) | At negative energy, equal or nearly equal masses can follow any class of such loops and return with the same velocities. Angular momentum can be arbitrarily small with either sign, but must be nonzero in this construction. |
| [The same incoming collapse](drafts/six_exits.md) | With equal masses starting at an equilateral triangle, small changes in velocity alone can approach six different outgoing lines while preserving zero energy and zero angular momentum. |

The last claim concerns limits of nearby trajectories. It gives no rule for choosing what physical bodies do at an exact triple collision. See also [exact lineups from a fixed triangle](LineupSequences.md) and the [Lean theorem about the first lineup](FirstAlignment.md).
