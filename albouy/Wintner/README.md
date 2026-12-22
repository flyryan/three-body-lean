# Must a turning plane have a symmetry?

[Read the 21-page paper](../../papers/reading/Wintner.pdf) · [Paper source](Wintner.tex) · [Main theorem](Bank/Answer.lean#L79) · [Check the proof](#check-the-proof)

For four distinct collinear limiting velocities, see [When can the plane turn in a four-body escape?](../../papers/turning/Turning.pdf) and its [proof package](../../papers/turning/README.md). It gives a spacing test and counts classes of whole motions at fixed masses.

**Yes, for the escaping motions described below.** Imagine four or more bodies that lie in one plane whenever you look late enough. Suppose the plane changes its orientation. If the bodies separate with distinct, noncentral limiting velocities, two of them must have equal masses. One fixed symmetry acts on both positions and velocities throughout the motion.

Conversely, [every list with a repeated mass](Bank/Answer.lean#L98) admits examples in this class. This answers part of [Wintner’s question, Problem 2 in Albouy, Cabral and Santos](https://arxiv.org/pdf/1305.3191#page=3). The general question remains open here.

**What if we specify all four limiting velocities?** [One symmetry test](diagram/README.md) treats four distinct noncentral points and the triangle with one point shared. The [calculator](diagram/README.md#run-the-test) takes the masses and six squared relative speeds. It distinguishes impossibility from an inconclusive answer.

## When it applies

Take any finite number of bodies greater than three, with positive masses and positive gravitational constant. Use the ordinary Newton equations in three dimensions on an open time interval that continues indefinitely into the future. Assume no collisions in that interval.

* **The bodies separate.** Each position divided by time has a limit, and these limits are all different. The equations imply that the velocities have the same limits. There is no assumed rate of convergence.
* **The velocity configuration is noncentral.** Imagine using the limiting velocities as positions and computing the Newtonian accelerations there. These accelerations, relative to the center of mass, must not all be the same scalar multiple of the centered positions.
* **The bodies are coplanar at every sufficiently late time.** No single plane contains all the centered positions throughout the interval. Equivalently, no fixed nonzero vector is perpendicular to all pair differences at all times. This formulation also handles instants when all the bodies line up.

This theorem leaves out bounded motions, clusters whose members have the same limiting velocity, and central configurations of limiting velocities.

**What if the distinct central velocities lie on a line?** The [offset test](shear/README.md) proves central inversion except at finitely many values of a shear. Only three mass patterns can work for every shear. The [paper](shear/LineAtInfinity.pdf) constructs examples for all three.

**What if four velocities are equally spaced on that line?** Then [matching the masses at opposite points](steps/README.md) is necessary and sufficient. Necessity includes the exceptional shears. The [extended calculator](steps/README.md#run-the-calculator) takes the same ten inputs as the earlier test.

**What if the gaps are arbitrary?** With four distinct velocity points on a line and [algebraically independent mass ratios](uneven/README.md), eventual coplanarity forces a fixed plane. The [16-page paper](uneven/VelocityLine.pdf) also treats the central diagram at 0, 2, 3, 6 with masses 195, 52, 21, 780. [Try the calculator](uneven/README.md#run-the-calculator) on this case and two variations.

**Can the masses alone rule out a turn for every spacing?** For four distinct velocities on a line, [one polynomial in the mass ratios](uneven/masses/README.md) excludes turning on an open dense set. [The 11-page paper](uneven/masses/MassGrid.pdf) bounds the number of exceptions when each body draws from the same finite list of positive masses.

**Which gaps can work for those masses?** Read the four masses in order along the velocity line. For A, B, B, A the outside gaps must match, and that is sufficient. For every other order at most one pattern up to scale remains. [Read the paper](uneven/masses/spacing/Spacings.pdf) or [check the count](uneven/masses/spacing/README.md).

**Can a remaining pattern be impossible?** Yes. With four distinct limiting velocities on a line, masses in the proportions 1, 2, 3, 4 force a fixed plane in every order if the bodies are eventually coplanar. [Read the paper](uneven/masses/spacing/box/FourMasses.pdf) or [check the proof](uneven/masses/spacing/box/README.md).

**How many different motions can turn?** Suppose the four limiting velocities are distinct points on a line. If the masses split into two equal pairs, there is a continuum of such motions. Otherwise there are [at most 672](uneven/masses/spacing/profiles/finite/README.md) up to a single change of frame, time origin and Newtonian scale. We do not know whether any unpaired list allows even one. The [paper](uneven/masses/spacing/profiles/finite/FiniteMotions.pdf) derives the bound for all four labels.

**Which gaps rule out a turn for every mass list?** Take gaps 2, 1, 3 between the four limiting velocities on a line. A single fixed normal works for every choice of masses, even after a small change to the gaps. See the [spacing theorem](uneven/masses/spacing/profiles/finite/sites/README.md) and the [paper](uneven/masses/spacing/profiles/finite/sites/VelocitySites.pdf).

**What if two bodies share a limiting velocity?** A [separate four-body result](paired/README.md) covers the case where the three distinct velocity limits form a triangle. The masses at the two single vertices must agree, even for an equilateral triangle. Conversely, if those two masses agree, [a motion of this kind exists](paired/arrival/README.md). That proof chooses the triangle. With all four velocities prescribed, [the two sides from the shared vertex must also be equal](paired/triangles/README.md). That extra condition suffices. [Read the paper on necessity](paired/TurningPair.pdf) or [check the proof](paired/README.md#reproduction). The [angular momentum criterion](paired/rotor/README.md) also gives the rate at which the plane turns.

## What the symmetry does

Subtract the position and velocity of the center of mass. The [symmetry](Oar/Motion.lean#L47) is a reflection, a half-turn or inversion through the origin. It permutes the bodies, moving at least two of them, and only exchanges bodies of equal mass. The same map and the same permutation work at every time in the interval, even before the assumed coplanarity begins.

To see why a repeated mass is enough to construct an example, let two equal masses have opposite limiting velocities along the second axis and opposite constant offsets along the third. Give one other body zero limiting velocity and put the remaining limiting velocities at distinct positive points of the first axis. A half-turn about the first axis exchanges the equal bodies and fixes all the rest. The velocities and offsets together span three directions, so no single plane can hold the motion. Section 20 of the paper explains how to obtain a true Newtonian solution on a future ray with these data.

## How the proof works

At large times, each position is a linear term, a logarithmic correction and a constant offset, up to an error tending to zero. The limiting velocities alone can have a symmetry that the offsets break. The proof uses the coplanarity equations at successively higher orders to show that a symmetry of the velocities also respects the offsets. Together these data determine the motion.

1. The [physical theorem](Bank/Answer.lean#L79) states both Newton equations in physical time. Its hypotheses include [separation](Horizon/Separate.lean#L17), [noncentrality](Beam/Rail.lean#L21) and the absence of a [fixed plane](Four/Plane.lean#L14).
2. The [four-body proof](Keel/Newton.lean#L31) treats four labels. For more labels the [proof](Bank/Match.lean#L94) uses the [geometric reduction](Wake/Answer.lean#L54), [moment identities](Inlet/All.lean#L46) and [reflection argument](Sill/Match.lean#L103). Sections 3–19 of the paper describe these steps. For background on the expansion see [Duignan, Moeckel, Montgomery and Yu, Theorem 4.1](https://arxiv.org/pdf/1910.05871#page=12).
3. In Lean, [inversion](Chords/Barycenter.lean#L20) acts on centered coordinates. For [reflection and half-turn](Tilt/Mirror.lean#L12), the proof uses [pair differences](Four/Images.lean#L51). Taking the mass-weighted average over the second label gives the corresponding identity for each centered coordinate.
4. The [existence construction](Oar/Answer.lean#L31) works for all positive masses with a repeated entry. It asserts existence on some future ray. It makes no claim about continuing the example indefinitely into the past.

## Check the proof

This standalone package has its own build. It includes 75 modules shared with the [constant-inclination package](../Inclination/README.md), so the two module counts overlap. From the repository root, with Git and [elan](https://github.com/leanprover/elan) installed, run the following commands on macOS or Linux. Allow space for a separate Mathlib cache.

```sh
cd albouy/Wintner
lake exe cache get
lake env bash verify.sh
```

[The script](verify.sh) checks the source hashes, builds all 781 mathematical modules in a clean directory with warnings treated as errors, prints the [main statements and axioms](AuditBank.lean), [scans every exported declaration](Inspect.lean) and replays the entire dependency closure with `leanchecker --verbose --fresh AuditBank`. Check for a successful exit and the line `Clean compilation, dependency audit and fresh kernel replay passed.` To rebuild the paper separately, run `tectonic Wintner.tex`.

The checked versions are Lean 4.36.0 and [this Mathlib revision](https://github.com/leanprover-community/mathlib4/commit/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). The audit counted 15,581 exported constants including 4,625 named theorems. The only axioms used were propositional extensionality, classical choice and quotient soundness. No numerical trajectory data enter the proof.

Ryan Duff directed the investigation. OpenAI Codex developed the argument, prepared the paper and wrote and tested the Lean proofs. A separate AI-assisted review checked the hypotheses, centered formulation and examples, rebuilt the sources and replayed the proofs. This draft awaits human peer review.
