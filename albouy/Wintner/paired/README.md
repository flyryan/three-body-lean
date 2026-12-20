# When two of four bodies share a limiting velocity

[Eight-page paper](TurningPair.pdf) · [How the proof starts](Derivation.md) · [Symmetry theorem](Tern/Answer.lean#L34) · [Axis](ProbeEndpoint.lean#L41) · [Existence](arrival/README.md) · [Check the proof](#reproduction) · [Project](../../../README.md)

**The other two bodies must have equal masses.** This holds for four escaping bodies under the assumptions below. More is true. One fixed symmetry exchanges those two bodies for the whole motion, even if we only know the four positions are coplanar at late times.

Imagine dividing every position by the time on the clock, then watching as time grows. The four points tend to the vertices of a triangle. Two points approach the same vertex. Before rescaling, those two bodies actually grow farther apart. Their separation grows like the two-thirds power of time, while the other distances grow linearly.

This treats one case of [Wintner’s question](https://arxiv.org/pdf/1305.3191#page=3) about whether staying in a plane that turns requires symmetry. The [distinct-velocity theorem](../README.md) treats a different set of motions and allows more than four bodies.

## Exact assumptions

Take four positive masses in ordinary three-dimensional Newtonian gravity with a positive gravitational constant. The motion is collision-free on one open interval that extends indefinitely into the future. Denote the positions by $`q_\ell(t)`$.

* **Three limiting velocities.** Each $`q_\ell(t)/t`$ tends to a finite vector $`u_\ell`$. Use labels $`o,i`$ for the two bodies with $`u_o=u_i`$ and $`j,k`$ for the others. The differences $`u_j-u_o`$ and $`u_k-u_o`$ must be linearly independent. An equilateral triangle is allowed.
* **A plane at each late time.** At every sufficiently large time, some nonzero vector is perpendicular to all six relative positions.
* **No fixed orientation.** No one nonzero vector works throughout the interval. This rules out a plane that only translates. We need no separate assumption about lineups. The [determinant argument](triangles/README.md#what-one-snapshot-reveals) rules them out under these hypotheses.

The only assumed limits use positions. Neither velocity convergence nor a rate of escape has to be supplied.

## The two possible symmetries

The line joining $`o`$ to $`i`$ has a fixed direction $`d`$. In coordinates centered at the center of mass, the same operation at every instant preserves the configuration and the velocities.

1. A **half-turn** about $`d`$ exchanges $`j,k`$ and fixes $`o,i`$ individually.
2. A **reflection** in the plane perpendicular to $`d`$ exchanges $`j,k`$ and also exchanges $`o,i`$. This possibility requires $`m_o=m_i`$ as well.

Exactly one of these two descriptions applies. The edges joining the members of each pair are perpendicular in the first case and parallel in the second. In both, $`m_j=m_k`$. For example, if the two bodies at the single vertices have different masses, any such late coplanarity forces a fixed plane.

The [Lean theorem](Tern/Answer.lean#L34) uses **differences** of positions and velocities. This makes the claim independent of a shared translation or constant drift. To get centered coordinates, take a mass-weighted average over the second label in each difference. The permutation preserves the mass of every label. The [axis statement](ProbeEndpoint.lean#L41) also identifies $`d`$ with the limit of the unit vector from $`o`$ to $`i`$ and proves that their relative position and velocity are parallel to $`d`$ throughout. There is a [distance-only consequence](Tern/Answer.lean#L54).

**The mass condition is also sufficient for existence.** Choose the pair in advance. If the other two bodies have equal masses, [a companion proof](arrival/README.md) constructs a motion with a turning plane on a future interval. It chooses the triangle of limiting velocities.

**Choose the velocities too.** The [prescribed triangle theorem](triangles/README.md) adds just one test. The sides from the shared vertex must have equal length. A half-turn is then possible, and the reflection is possible exactly when the masses sharing the vertex are also equal. [Paper](triangles/LimitingTriangle.pdf) · [Verification](triangles/README.md#reproduction)

**Add the angular momentum.** Its direction selects the symmetry. For each allowed symmetry, [every nonzero signed coefficient](rotor/README.md#the-turning-law) occurs in the inverse-square law for the turning rate.

These results do not classify motions with bounded size, collinear limiting velocities or two double vertices. None of these proofs continues Newton’s equations through a collision or gives a general answer for arbitrary motions in a turning plane.

## Reading the proof

The [paper](TurningPair.pdf) gives the precise statement on the first page. Section 2 collects the earlier estimates. [The guide](Derivation.md) explains why the physical hypotheses give those estimates, including in the equilateral case. Sections 3–6 of the paper rule out a remaining displacement of one track relative to its partner. Sections 7–8 explain why differences that decay at infinity must vanish at every finite time.

[Editable paper](TurningPair.tex) · [The original question](https://doi.org/10.1007/s10569-012-9431-1) · [Earlier result with distinct velocities](../README.md)

## Reproduction

From the repository root, use [Lean 4.36.0](../lean-toolchain) and the [pinned mathlib revision](../lake-manifest.json) of the Wintner package. With Elan, Bash and either `sha256sum` or `shasum` installed, run

```sh
cd albouy/Wintner
lake exe cache get
lake env bash paired/verify.sh
```

The [script](verify.sh) checks the [source hashes](Sources.sha256), prints a fresh build directory, compiles all [407 modules](proof.list) with warnings treated as errors, [audits their axioms](Inspect.lean) and runs a fresh transitive Lean kernel replay. It reuses 148 source files from the distinct-velocity proof. The remaining 259 modules are in this folder. The earlier project does not need to be built first.

For the supplementary axis statement, pass the directory printed in the preceding step. For example, if the directory ends in `build/paired.ABCDEFGH`, run

```sh
lake env bash paired/axis.sh build/paired.ABCDEFGH
```

[This check](axis.sh) compares the sources in that build, compiles the [additional theorem](ProbeEndpoint.lean), prints its axiom dependencies and runs another fresh transitive replay. The [extra hashes](Endpoint.sha256) cover the statement and script.

To check existence, pass the same build directory to the [construction script](arrival/README.md#reproduction).

Run `python3 -IB paired/tern_check.py` for optional exact rational tests. They exercise the offset formulas, exceptional case and final estimates including deliberately changed signs. Lean does not use their outputs. To rebuild the paper with Tectonic 0.17.0 and its cached bundle, use `cd paired` then `SOURCE_DATE_EPOCH=1797724800 tectonic --only-cached --untrusted TurningPair.tex`.

## What was checked

The 407-module proof contains 7,109 audited exported constants, including 2,675 named theorems. The audit found only propositional extensionality, classical choice and quotient soundness. The axis corollary uses those same standard axioms. There are no trajectory files, numerical hypotheses or assumed asymptotic expansions.

Ryan Duff directed the research. OpenAI Codex developed the proofs and prepared the paper and guide. A separate AI-assisted review rebuilt the sources, replayed the proofs, checked the hypotheses against the paper and derived the axis statement from the same proof. There has been no human peer review. No priority claim is made.
