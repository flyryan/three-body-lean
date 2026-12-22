# Which algebraic conditions can survive three-body motion?

Imagine fixing the total energy and all three components of the angular momentum of three gravitating bodies. The full family of possible states then has dimension eight. Could one further polynomial restriction on how the bodies start stay true as they move?

**Only when angular momentum is zero.** In that case the extra restriction selects the possible orientations of the plane of motion. At a lineup the positions alone can hide that plane. Two sets of velocities can give the same positions, energy and angular momentum, yet only one belongs to the family. [Page 3 of the classification paper](papers/Fifth.pdf#page=3) works through an example.

This is a partial answer to [Problem 3 of Albouy, Cabral and Santos](https://arxiv.org/pdf/1305.3191#page=3) for three given positive masses. The papers are research drafts. The formal statements have Lean proofs, separate AI-assisted checks and fresh kernel replays. Human specialist review is pending.

## Read the papers

* **[Polynomial identities and velocity choices on a three-body escape](../../papers/escape/Escape.pdf)** · 19 pages. A noncollinear, nonequilateral velocity triangle may have two equal sides. One scalene configuration gives a different conclusion from a permanent equality. [Statements](../../papers/escape/Statements.md) · [Proof and checks](../../papers/escape/README.md) · [Browse all modules](../../papers/escape-modules/README.md).

* **[The fifth constraint in three-body motion](papers/Fifth.pdf)** · 21 pages. Classifies all families on a fixed joint level whose components each have dimension seven. The proof excludes an extra condition on the velocities that could leave all six position coordinates algebraically free. It also describes which lineups are limits of triangles. [Lean statement](lean/proof/ClosureFinal.lean) · [Proof guide and reproduction](Verification.md).
* **[A gap in the possible dimensions of invariant three-body families](papers/Gap.pdf)** · 34 pages. The largest proper algebraic families have dimension six at nonzero angular momentum and seven at zero. Examples attain both bounds at every energy. [Lean statement](lean/proof/FrameSharp.lean) · [Separate proof package](papers/Proof19.zip).
* **[Invariant hypersurfaces for three Newtonian bodies](papers/Centered.pdf)** · 9 pages. Before fixing the conserved quantities, a preserved irreducible algebraic hypersurface must be a component of an equation in energy and angular momentum. This result uses the phase ring with distances. [Lean statement for motions](lean/proof/PhysicalResult.lean) · [Separate proof package](papers/Proof07.zip).

## What the classification says

Use ordinary three-dimensional motion in the center-of-mass frame, with labeled bodies, positive masses and a positive gravitational constant. All three positions must be distinct. A family is preserved if membership at one time guarantees membership throughout each connected collision-free interval.

On a fixed energy surface, the family must consist of exactly the regular states satisfying some finite list of Cartesian polynomial equations. The condition on angular momentum fixes the **whole vector**. Count independent constraints using all polynomial identities of the family in the twelve relative coordinates. One written equation can impose several independent conditions over the reals.

For the classification, every irreducible component must have exactly five independent constraints. Write *x* and *y* for the position differences from body 1 to 2 and from body 2 to 3. Write *u* and *w* for the two corresponding velocity differences. At zero angular momentum choose a nonempty list of irreducible homogeneous real polynomials in three variables, each taking both positive and negative values. Let *F* be their product.

$$
F(x \times y) = F(x \times u) = F(x \times w) = 0.
$$

Every such choice gives a preserved family of the specified dimension. Every family in the classification arises this way. The list is unique up to nonzero constant factors, order and repetitions.

For a triangle, the first cross product points perpendicular to its plane. At a lineup, the velocity tests can still determine the plane. When all four vectors lie on one line, all three tests vanish. The state then belongs even if no allowed plane contains its line. [The limit criterion](lean/proof/ClosureFinal.lean) tells when a sequence of triangles in the family can approach it.

**What if the condition uses only distances?** Any nonzero polynomial equation in the three mutual distances that holds throughout a preserved family on the level [costs at least two dimensions](lean/proof/AllDistances.lean). The seven-dimensional families allow the triangle to change shape.

## Where the question remains open

The classification does not cover every smaller family, a mixture of components of different dimensions, or all families that range over many energy and angular momentum values. The proofs concern restrictions on sets of initial states. They supply no general formula for predicting the motion, and they do not continue an orbit through a collision.

Ryan Duff directed the research. OpenAI Codex developed the arguments, wrote the Lean proofs and prepared the drafts. [Verification details](Verification.md) describe the scope of the checks and the remaining questions for reviewers.
