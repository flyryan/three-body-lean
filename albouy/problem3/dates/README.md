# Several observations of one orbit

[Read the 12-page paper](SeveralDates.pdf) · [TeX source](SeveralDates.tex) · [Formal statements](#formal-statements) · [Reproduction](#reproduction)

Suppose you follow three bodies on a short stretch of one orbit. An equation in the states at times $`-2t,t,3t`$ holds for every small $`t`$. Could the equation reveal that all three observations came from the same orbit?

**For suitable motions, no.** If the equation is polynomial, it still holds when you choose the three states independently, with the same masses, gravity, energy and angular momentum. You may even put the time in the polynomial and then choose its value independently too.

The observation dates matter. For example, take three equally spaced dates,

$$
s-t,\qquad s,\qquad s+t.
$$

Keep $`s`$ fixed and the middle observation never changes. Take a coordinate that varies among the allowed states. Its fixed value at the middle date gives an extra equation. Allow $`s`$ and $`t`$ to vary, and the independence conclusion holds again on every arc that passes the [one-state test](../ordinary/README.md).

## Two different tests

Use positive masses and gravity. Work in the center-of-mass frame, on a nonempty open interval of ordinary collision-free Newtonian motion. Fix any real energy and the full angular momentum vector $`L`$. A state records the positions, velocities, mutual distances and reciprocal distances. Polynomial coefficients may be arbitrary real numbers.

Choose a nonempty finite list of real rates $`b_i`$. Observe the state at every listed date $`s+b_i t`$. We ask whether every polynomial identity on these observations must hold on the whole product of independent states, with the time variables also free.

| What varies | When the test can work |
| --- | --- |
| The increment $`t`$ alone, from a fixed origin $`s`$ on the arc | All rates are **distinct and nonzero**. |
| Both $`s`$ and $`t`$ | All rates are **distinct**. Zero is allowed. |

Both rows require a choice of comparison states.

- **In space**, such an arc exists exactly when $`L\ne0`$ and the stated rate conditions hold.
- **In a prescribed plane**, all positions and velocities must belong to the plane through the origin, and $`L`$ must be normal to it or zero. With this compatibility, the rate conditions suffice at every energy.

With the origin fixed, one launch works for a **prescribed countable collection** of allowed lists. This includes every finite list of distinct nonzero rational rates. Typicality is measured in the eight spatial or six planar readings on [page 3](SeveralDates.pdf#page=3). Every qualifying state realizing typical readings works. The readings that can be realized contain an open set.

When both variables move, **one arc works for every finite list** of distinct real rates if and only if every polynomial equation in one state that holds throughout that arc holds on the entire comparison level. For any prescribed countable collection of allowed fixed-origin lists, all but countably many origins on this arc work simultaneously. The excluded origins can depend on the collection.

These statements concern an identity throughout a family of admissible dates. They give no data recovery rule from a finite set of readings, statistical independence, numerical stability or density in the ordinary Euclidean topology. The classification of exceptional invariant families in [Problem 3](https://arxiv.org/pdf/1305.3191#page=3) remains open.

## Why a binary orbit enters the proof

We test a candidate polynomial equation on states with one body very far from a tightly bound pair. Even with the total energy and angular momentum fixed, the limiting Kepler period can be arbitrarily short. Following one limiting revolution translates two time arguments by the same small amount. A [finite-dimensional argument](SeveralDates.pdf#page=5) rules out a nonconstant quotient with this property. The rest of the proof turns the resulting algebraic test on independent states into actual launches on one orbit. The tight pair is a comparison used in the proof. We impose no such condition on the observed orbit.

## Formal statements

The namespace is `Three`. The formal proof uses the [autonomous level result](../ordinary/README.md) and [the theorem for one observation with time](../time/README.md).

| Result | Lean source |
| --- | --- |
| Fixed-origin existence and necessary conditions | [FastCatalog.ordinary and prescribed](lean/proof/FastCatalogFinal.lean) |
| One launch for a countable family | [FastCatalog.catalog and plane_catalog](lean/proof/FastCatalogMany.lean) |
| A given arc with two free date variables | [FastOrigin.spatial and planar](lean/proof/FastOriginFinal.lean) |
| The fixed origins to exclude on that arc | [FastOrigin.simultaneous](lean/proof/FastOriginLists.lean) |
| Uncountably many first dates and increments, in the coordinates of the first observation | [FastOrigin.two](lean/proof/FastOriginTwo.lean) |
| Uniform shift bound and rational-function argument | [FastMesh.translation](lean/proof/FastMeshFinal.lean) · [FastHead.rigid](lean/proof/FastHeadFinal.lean) |

## Reproduction

Use Bash, Git, [elan](https://github.com/leanprover/elan) and either `sha256sum` or `shasum`. Keep the three sibling folders `ordinary`, `time` and `dates` together. From the repository root run

```sh
cd albouy/problem3/ordinary/lean
lake exe cache get
lake env bash ../../dates/lean/verify.sh
```

The [script](lean/verify.sh) checks all three source inventories, builds the 1,840 prerequisite modules, runs their axiom scan and builds both extensions in a fresh directory. It checks [the 86 earlier modules](../time/lean/modules.txt) and [109 new modules](lean/modules.txt) together using [VerifiedDates](lean/proof/VerifiedDates.lean), then runs `leanchecker --fresh` on the combined imports. Allow several gigabytes of disk space and substantial build time. The first run needs network access for the toolchain and library cache.

If you already built the exact ordinary package, pass the absolute path printed as `New output at` by its verification script. From the same ordinary Lean directory run

```sh
lake env bash ../../dates/lean/verify.sh /absolute/path/to/ordinary/build
```

This option reuses only the prerequisite build. It still rebuilds both extensions and replays their transitive dependencies. Look for exit status zero and `Several-date comparison passed compilation, axiom checks and fresh replay.` A failed or incomplete run is inconclusive. To typeset the paper, run `tectonic SeveralDates.tex` from this directory.

Ryan Duff directed the research. OpenAI Codex developed the mathematics, formalized the arguments and prepared the exposition. A separate AI-assisted check rebuilt the extensions, examined their hypotheses and ran a fresh kernel replay. The combined scan covered 1,332 declarations including 892 theorems. Only propositional extensionality, classical choice and the quotient axiom appeared. No external numerical assumption is used. Human peer review remains separate.
