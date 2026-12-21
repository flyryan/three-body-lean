# What can we predict about three bodies?

Place masses 3, 4 and 5 at the corners of a right triangle. The side opposite mass 3 has length 3, and likewise for 4 and 5. Set the gravitational constant to one and let go from rest. **The lightest body escapes. The other two orbit each other. None collide.** We can even bound the distance between the two heavier bodies after more than a thousand close passes.

Here are three ways to explore the problem.

* **Curious about the motion?** [Follow the escaping triangle](readers/ESCAPE.md) from the first fall to time 1,000. Find out [how Stefan Ernst’s idea helps predict the distance](readers/ESCAPE.md#how-does-stefan-ernsts-idea-enter).
* **Looking for a mathematical argument?** [Start with the plane of the triangle](readers/PLANES.md), then see [which equations a single orbit can test](readers/IDENTITIES.md).
* **Checking the proofs in Lean?** [Pick a result and its shortest documented check](CHECKING.md). The tilt proof stands alone. The combined forecast check requires both verified flights.

## How much can one observation tell us?

**A still image can mislead.** Measure the tilt of a triangle from the plane perpendicular to its nonzero angular momentum. The angle can be 45° at one instant. It cannot stay there throughout an open interval. A lasting right angle requires two equal masses and a symmetry of their velocities as well as their positions. [See the 90° example](readers/PLANES.md).

**One number recorded over time can be surprisingly informative.** Imagine watching how spread out the three masses are, without seeing individual paths. Near a two-body collision, the exact shape of that graph can identify the motion. With known masses and gravity, [why do 16 and 20 both appear?](readers/SIZE.md)

**Sometimes a whole orbit still leaves a choice.** With zero angular momentum the motion stays in one plane. An equation saying the height is zero works all along that orbit. Tilt the whole experiment and it may fail. [See when one orbit can speak for every state at the same energy and angular momentum](readers/IDENTITIES.md).

## Can a plane turn without a symmetry?

For four or more escaping bodies, [Wintner’s question](readers/PLANES.md#what-changes-with-four-or-more-bodies) leads to an unexpected picture. Plot where each body is going. Even [four dots on a line](readers/SPACING.md) can tell you when a turning plane is possible. The general question remains open.

## Where else to look

[First lineups and falls](readers/FALLS.md) · [Close passes and collisions](readers/PASSES.md) · [Prediction and its limits](readers/LIMITS.md) · [All topics by question](readers/INDEX.md)

The examples assume Newtonian point masses. The project specifies [how to continue a two-body collision](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Spatial.md#what-counts-as-continuing-the-motion). A general decision test for a future triple collision remains open here.

Most links refer to [this published snapshot](https://github.com/flyryan/three-body-lean/commit/2d497629f975f00c8a0c965fe636f298ef39c1bf). The [four-mass example](readers/SPACING.md#can-we-rule-out-a-turn-for-masses-1-2-3-and-4) and the checkout instructions use [revision 3bc0efb7](https://github.com/flyryan/three-body-lean/commit/3bc0efb79d2d7df23feeadedf292c95b773aa80f). Ryan Duff directed the research. Codex developed proofs and drafts with AI-assisted checks. Lean checks formal statements under their stated assumptions. [Some larger numerical ranges still use outside calculations](https://github.com/flyryan/three-body-lean/blob/3bc0efb79d2d7df23feeadedf292c95b773aa80f/docs/Verification.md#where-the-proofs-stop). The papers are research drafts awaiting human review.
