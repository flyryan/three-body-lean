# Which equations hold when three bodies stay on a line?

[Read the 23-page paper](paper/Collinear.pdf) · [Check the Lean proofs](Verification.md) · [Paper source](paper/source/Collinear.tex)

Release three equal masses from rest with a gap of one unit on the left and two on the right. The middle body falls left faster than the rightmost body does. **The second gap starts growing.** The two gaps change proportion.

Suppose a polynomial in the positions and velocities equals zero throughout any open stretch of that motion. [Theorem 1](paper/Collinear.pdf#page=2) says it must also equal zero for **every state on that line with the same order and energy** and with all velocities along the line. The conclusion covers polynomials of any degree, including ones chosen after seeing the motion.

## Two types of collinear motion

The result applies to any positive masses, any positive gravitational constant and every energy. The positions and velocities are measured in the center-of-mass frame. All three bodies must stay aligned on a collision-free interval. A single lineup says too little.

| What happens to the ratio of the two gaps? | Where else must every equation from the motion hold? |
| --- | --- |
| [It changes](lean/proof/LineAllFinal.lean) | The line is fixed. One can vary both gaps and all velocities along the line while retaining the energy and the order of the labeled bodies. |
| [It stays constant](lean/proof/LineCompleteFinal.lean) | The shape is an Euler central configuration. One edge obeys the two-body Kepler equation. Hold the shape, energy, angular momentum and scaled eccentricity vector fixed. The equations hold throughout that set, even when the physical motion visits only one part. |

The statement concerns exact polynomial **equalities**. For example, a pair of outward and inward velocities can obey all the same equations even though a condition on the sign of the velocity distinguishes them. [Both examples have Lean proofs](paper/Collinear.pdf#page=4).

## Which whole families can persist?

Call a family preserved if every ordinary motion that meets it stays in it. At a given energy and angular momentum vector, consider families selected by polynomial equations among the physical states on that level. [Theorem 2](paper/Collinear.pdf#page=3) gives a complete list of the preserved families that stay collinear.

* **[Nonzero angular momentum](lean/proof/ApsisBlocksFinal.lean)** forces a fixed Euler shape on each arc. For each allowed shape the family can retain all orientations of the Kepler orbit, or finitely many choices of its eccentricity vector.
* **[Zero angular momentum](lean/proof/RayFormsFinal.lean)** allows a polynomial choice of directions on the unit sphere. Each piece takes a fixed radial Euler shape or an entire order of the three bodies. All compatible radii and speeds are included.

Finite unions of these pieces work, including the empty union. The [combined theorem](lean/proof/LineCatalogDescription.lean) proves both directions. If a set is already defined by polynomial equations across all energies, [one may test each level separately](lean/proof/LineCatalogFinal.lean). Choosing an arbitrary list at every level need not produce a globally algebraic set.

## What remains open?

[Albouy, Cabral and Santos, Problem 3](https://arxiv.org/pdf/1305.3191#page=3) asks about invariant algebraic families for three given masses. This classification settles the part in which the bodies remain collinear. It leaves the exceptional motions that form a noncollinear triangle, including those that stay in a plane. It makes no assertion about continuation through collisions.

Ryan Duff directed the research. OpenAI Codex developed the mathematical arguments, formalized them in Lean and prepared the paper. A separate AI-assisted review contributed to the proof and the two examples, inspected the statements and repeated the checks. The [verification record](checks.json) distinguishes the Lean proofs from finite tests. Human peer review remains outstanding.
