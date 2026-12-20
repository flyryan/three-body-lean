# Does the observation time add a polynomial identity?

[Read the eight-page paper](ObservationTime.pdf) · [TeX source](ObservationTime.tex) · [Autonomous result](../ordinary/README.md) · [Reproduce the checks](#reproduction)

Suppose that a polynomial equation about three bodies holds along one orbit. For some orbits, that already tells us the equation holds for **every** state with the same energy and angular momentum. Now let the polynomial use the time at which the state occurs. Could this single extra variable reveal a new exact relation?

**The same orbits pass both tests.** If the original test works, the timed equation holds for every state on the level and every real time, chosen independently. This is special to the dynamics. For a particle with $`x(t)=t`$ on a line, no nonzero polynomial in position alone vanishes on an open arc, yet $`x-t`$ vanishes everywhere on it.

## Conditions and scope

Fix positive masses and gravity. Work in the center-of-mass frame, with any real energy and the full angular momentum vector $`L`$ fixed. Use a nonempty open interval of ordinary Newtonian motion, with all three bodies distinct. A state polynomial may use relative positions, velocities, the three distances and their reciprocals, with arbitrary real coefficients.

| States used for comparison | When one such arc exists |
| --- | --- |
| All spatial states on the level | Exactly when $`L\ne 0`$ |
| Positions and velocities in a prescribed plane through the origin | Exactly when $`L`$ is normal to that plane, including $`L=0`$ |

For such a motion $`X(t)`$, a polynomial that vanishes throughout the arc satisfies

$$
P(t,X(t))\equiv 0\ \Longrightarrow\ P(u,Y)=0
$$

for **every** real $`u`$ and **every** state $`Y`$ in the chosen comparison set. Conversely, the timed test includes the original test by ignoring the time variable. The statement concerns one state per evaluation along a whole open interval. It gives no reconstruction guarantee from finitely many readings. The [several-date theorem](../dates/README.md) treats equations involving multiple observations of the same motion.

The typicality statements use the same [eight spatial or six planar readings](ObservationTime.pdf#page=7) as the autonomous result. For a dense set of full Lebesgue measure in those reading coordinates, all qualifying realizations pass the test. Realizable readings contain an open set. The plane must be chosen before using the six-reading result.

## Why time can be removed

Differentiate a proposed relation and eliminate its highest power of time. If a new relation survives at the lowest possible degree, the top two coefficients give a rational function of the state advancing at unit speed. To exclude that possibility on the prescribed level, place the third mass far from a bound pair. The limiting pair is periodic. The first correction to the outgoing speed would force a nonzero change around a closed Kepler ellipse. Sections 2–5 of the paper give the construction and explain why a vanishing denominator causes no gap.

This comparison concerns a prescribed level, including arbitrary negative, zero and positive energy. See [Julliard-Tosel on Bruns' theorem](https://doi.org/10.1023/A:1008346516349) for the general first-integral question and [Albouy, Cabral and Santos, Problem 3](https://arxiv.org/pdf/1305.3191#page=3) for the broader question about special motions. Classifying every exceptional trajectory remains outside this result.

## Formal statements

Each declaration belongs to the `Three` namespace.

- [`PoleTime.ordinary` and `exceptions`](lean/proof/PoleTimeFinal.lean) cover spatial existence and the exceptional sets. [`same`, `equivalent` and `typical`](lean/proof/PoleTimePhysical.lean) give the same-arc and same-launch implications.
- [`PoleFlat.ordinary`, `same`, `equivalent` and `prescribed`](lean/proof/PoleFlatFinal.lean) give the prescribed-plane results.
- [`PoleChart.Site.no_clock`](lean/proof/PoleTestFinal.lean) and [`PoleFlat.no_clock`](lean/proof/PoleFlatClock.lean) exclude the cleared unit-derivative identity. [`PoleClock.Field.impossible`](lean/proof/PoleClockFinal.lean) handles the limiting period.

## Reproduction

Use Bash, Git, [elan](https://github.com/leanprover/elan) and either `sha256sum` or `shasum`. Keep this folder next to [ordinary](../ordinary/README.md). From the repository root run

```sh
cd albouy/problem3/ordinary/lean
lake exe cache get
lake env bash ../../time/lean/verify.sh
```

The [script](lean/verify.sh) checks digests for the pinned ordinary sources and the companion, then uses a fresh output directory. It compiles the 1,840 prerequisite modules, runs their axiom scan, adds the [86 modules](lean/modules.txt) here, runs the [companion scan](lean/proof/VerifiedTime.lean) and asks `leanchecker --fresh` to replay the combined dependency graph. Allow time and several gigabytes of free space. The first run needs network access to retrieve the toolchain and the library cache.

If you already built this exact ordinary package, you can supply the absolute path printed as `New output at` by its verification script. This skips rebuilding its modules and repeats the fresh kernel replay of the full dependency graph. From the same ordinary Lean directory run

```sh
lake env bash ../../time/lean/verify.sh /absolute/path/to/ordinary/build
```

Check for exit code zero and the line `Time comparison passed compilation, axiom checks and fresh replay.` A failed or incomplete run is inconclusive. To typeset the paper from this directory, use `tectonic ObservationTime.tex`.

Ryan Duff directed this research. OpenAI Codex developed the argument, Lean proofs and exposition. A separate AI-assisted review checked the statements, rebuilt the companion, audited its 833 declarations including 575 theorems and replayed the proof with Lean's kernel. The only axioms reported were propositional extensionality, classical choice and the quotient axiom. The result uses no external numerical certificate. These checks provide formal and AI-assisted verification. Human peer review remains separate.
