# Which polynomial identities can one three-body orbit detect?

[Read the 12-page proof guide](paper/Ordinary.pdf) · [Check the Lean proofs](Verification.md) · [Edit the paper](paper/source/Ordinary.tex)

Suppose an equation in the positions and velocities holds throughout a short stretch of a three-body orbit. Does it hold for **every state with the same energy and angular momentum**? For some starting states, the answer is yes for every polynomial of every degree.

| States being compared | When does such a starting state exist? |
| --- | --- |
| All spatial states with a prescribed energy and angular momentum vector | [Exactly when the angular momentum is nonzero](lean/proof/LevelCriterionFinal.lean) |
| Only states in one prescribed plane, with the same energy and angular momentum | [Always, including zero angular momentum](lean/proof/PlanarAllFinal.lean), provided the angular momentum is normal to the plane or zero |

The distinction has a physical cause. At zero angular momentum each motion stays in a single plane. The plane's equations hold at every instant on that orbit. Another orbit with the same energy can use a different plane.

## How much information is enough?

Choose a list of *N* polynomial measurements. At a suitable starting state, record their values and their first *N* − 1 time derivatives. These *N* rows decide exactly which linear combinations vanish on the whole comparison set. If the measurements are linearly independent there, fewer rows cannot work. See the [spatial proof](lean/proof/LevelListFinal.lean) and the [planar proof](lean/proof/PlanarAllDerivatives.lean).

The choice of starting state can work for **all degrees at once**. Sections 3 and 9 give eight spatial readings or six planar readings from which to reconstruct the state. Apart from a set of readings of Lebesgue measure zero, every admissible reconstruction with a genuine triangle and nonzero second radial rate works. An open set of readings admits such a reconstruction. A single finite derivative count for all degrees does not follow.

## Why it matters for invariant families

[Problem 3 of Albouy, Cabral and Santos](https://arxiv.org/pdf/1305.3191#page=3) asks whether other algebraic families of three-body motions exist beyond the familiar ones. Any family preserved by the motion and defined by Cartesian polynomial equations on a fixed energy level must include the entire comparison set if it contains one successful state.

This narrows the search to exceptional states. On each spatial level with nonzero angular momentum, the [complete set of failures](lean/proof/LevelCriterionFinal.lean) is a countable union of proper preserved algebraic families. Each has at least two further independent constraints. In a [fixed plane](lean/proof/PlaneGapFinal.lean), even with zero angular momentum, a proper preserved algebraic family also needs at least two more constraints. Their individual classification remains open.

## Scope

The bodies have fixed positive masses and obey Newtonian gravity with positive gravitational constant. Positions and velocities are centered. The energy can be positive, negative or zero. The theorem holds on ordinary collision-free open intervals. Equations may use real coefficients, positive pair distances and their reciprocals. They involve one state and have no explicit time variable.

The conclusion concerns exact polynomial equations. It gives no guarantee that an orbit visits every neighborhood, or that a specified numerical launch works. A planar orbit, for instance, always fails the spatial comparison.

Ryan Duff directed the research. OpenAI Codex developed the arguments, wrote the Lean proofs and prepared the guide. A separate AI-assisted review checked the statements and replayed the proofs. This is a research draft awaiting human specialist review.
