# When three ways to collapse become one

[Project](../README.md) · [Technical argument](drafts/first_lobe.md) · [Repeat the calculation](../checks/README.md#the-collapse-threshold)

Fix three equal masses at the corners of a low triangle. Its base is one unit long. The top body sits 0.133 units above the midpoint. Set the masses and the gravitational constant to one and hold the velocity of the center of mass fixed.

Pick the energy. How many ways can we set the three velocities so that the bodies eventually meet at a single point? Count a choice once, even if two formulas produce it. The collision time can vary.

**The draft predicts a transition near 0.05126395.** The table gives two examples on either side. The middle row refers to the exact transition, which the displayed decimal rounds off.

| Energy | Direct | After one lineup | Total |
| --- | ---: | ---: | ---: |
| 0.05 | 1 | 2 | 3 |
| Exact transition | 1 | 1 | 2 |
| 0.06 | 1 | 0 | 1 |

The proposed rule covers the entire nonnegative energy range. The first row gives the count below the transition and the last gives the count above it.

## Why two of the choices merge

Run the movie backward from triple collision. Follow the outgoing triangle through its first lineup. At a given energy, plot a measure of the triangle’s height against the time since that lineup, adjusting the size to match the original triangle. The target height is a horizontal line.

* If the peak rises above the line, the graph crosses it twice. Each crossing gives a different set of starting velocities when we reverse the movie again.
* At the transition the peak just touches the line. The two crossings coincide.
* With more energy the peak falls below the line. The two extra possibilities disappear.

This picture only counts crossings near that peak. The [technical argument](drafts/first_lobe.md#counting-and-resolving-the-merger) also has to show that the peak moves downward, that each crossing gives a distinct launch and that no later passage can return to the target. The proposed count allows earlier two-body collisions under the stated continuation rule.

## Evidence and limits

* **Lean checks the direct column.** The [unique direct launch](DirectCollapse.md) exists for every nonnegative energy and every noncollinear triangle of positive masses.
* **The calculation checks inequalities.** The [verifier](../checks/research/verify_first_lobe.py) runs with two sets of step sizes and precisions. Both give the same narrow interval for the transition. It also rejects a deliberately displaced set of samples. A second mesh shares code with the first.
* **The full count is a research draft.** It relies on the connection between Newton’s equations, the height graph and the exhaustive list of possibilities. The [extension to nearby unequal masses and scalene triangles](drafts/first_lobe.md#persistence-with-changes-of-masses-and-shape) gives no explicit radius for the neighborhood.

## What about a different triangle?

For every fixed noncollinear triangle the drafts propose dividing all nonnegative energies into finitely many intervals and individual exceptional energies. On each open interval the number of collapse velocities stays constant. Exceptional energies require their own analysis.

A [bounded range](drafts/energy_diagram.md) takes up to two rounds of exact equality tests in the proposed method. [Removing the upper limit](drafts/all_energies.md) takes up to eight rounds. Each round can ask many questions. An exact test answers whether a specified real number is precisely zero. Printing more decimal places cannot in general settle that question.

Even a complete list at one energy leaves a practical issue. An observed velocity comes with measurement error. Several entries in a list can agree with the measurement, and nearby velocities that miss the collision can agree with it too.
