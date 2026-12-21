# One equation for four masses

[Read the 11-page paper](MassGrid.pdf) · [Paper source](MassGrid.tex) · [Main theorem](LineOpen/Theorem.lean#L41) · [Count](MassCount/Bounds.lean#L34) · [Check the proof](#check-the-proof)

Four bodies fly apart. Draw their limiting velocities from one origin. The four tips are distinct points on a line, with any three consecutive gaps. Suppose the bodies themselves lie in a plane at every sufficiently late time. **Can the masses alone rule out a change of plane?**

**Yes, on an open dense set of mass lists.** One nonzero polynomial $`P`$ with rational coefficients works for all choices of velocities and all positive gravitational constants. If the plane turns, the masses in their original label order must satisfy

$$
P(m_1/m_0,m_2/m_0,m_3/m_0)=0.
$$

The proof gives no coefficients for $`P`$. The equation is necessary. A zero of the polynomial might still force a fixed plane. For particular exact inputs the [earlier calculator](../README.md#run-the-calculator) can sometimes decide the question.

What if we also know the gaps? [Four masses and three gaps](spacing/Spacings.pdf) gives an exact answer for the mass order A, B, B, A and [counts possible choices](spacing/README.md) when both the gaps and masses vary.

One concrete example goes further. The [four-mass paper](spacing/box/FourMasses.pdf) rules out a turn for masses in the proportions 1, 2, 3, 4 and gives an [explicit tolerance](spacing/box/README.md) for changing those proportions.

For every unpaired list the [shear bounds](spacing/profiles/README.md) restrict the shapes of the limiting data. Bounding the two scales left at zero shear gives [at most 672 late motions](spacing/profiles/finite/README.md) for the whole list. It remains open whether any unpaired list allows even one.

If the middle gap is large enough, a turn requires the gaps and masses to read the same backwards. See [the sharp threshold](spacing/profiles/finite/sites/README.md#a-sharp-spacing-threshold).

## How many assignments allow a turn?

Choose a set of $`H`$ distinct positive masses. Give each of the four labelled bodies any one of them, allowing repetition. Count a list once if **some** choice of velocities and initial states gives a turning motion under these hypotheses. The count $`N`$ satisfies

$$
3H^2-2H\le N\le C H^3
$$

for a universal constant $`C`$. Out of $`H^4`$ assignments the fraction therefore tends to zero. Here are the two arguments.

* [The lower bound](MassCount/Bounds.lean#L27) counts every list made of two matching pairs. Put one pair at the ends of an equally spaced velocity line and the other pair at the two interior points. [A turning motion exists](../../steps/README.md) for every such choice. With ten masses to choose from, this gives at least 280 of the 10,000 lists.
* [The upper bound](LineOpen/Sampling.lean#L68) counts zeros of the polynomial, including any that admit no such motion. Fixing the first mass leaves three independent choices of mass ratio. The number of zeros on this grid is at most the degree times $`H^2`$. There are $`H`$ ways to choose the first mass. We have no numerical value for the degree, and the gap between the exponents remains open.

## Can the masses be changed in one fixed direction?

[Yes](MassPath/Result.lean#L15). There is a single vector of **positive integer** increments, the first entry 1. Choose it before learning the starting masses. From any positive list, add the same nonnegative multiple of this vector to the masses. All but a uniformly bounded finite number of multiples give lists that force a fixed plane. In particular this works for all sufficiently small positive steps and all sufficiently large steps. Those thresholds can depend on the starting list.

[Every neighborhood of every positive list](LineOpen/Stable.lean#L17) also contains a rational list with an open neighborhood of its own on which the plane is forced to stay fixed. The direction and the neighborhoods are existence results.

## What the theorem assumes

Use ordinary spatial Newtonian motion with positive masses and gravity, without collisions on a connected open interval containing a future ray. For each body its position divided by time must tend to the indicated velocity. There is no assumed convergence rate. A fixed plane means that one nonzero normal is perpendicular to every pair displacement on the whole interval. The center of mass can move. A turn means no such normal exists.

The [earlier argument](../VelocityLine.pdf) excludes a turn for three algebraically independent mass ratios. That condition alone leaves every rational mass list open. To get one polynomial, the [new step](RealPatch/Uniform.lean#L58) transfers a finite list of real algebraic data from hypothetical exceptions to independent ratios. [The force equations](LineOpen/Rows.lean) provide just enough identities to obtain a contradiction even after the two changes of scale used in the earlier argument.

This addresses part of [Wintner’s question](../../README.md). It does not settle the general symmetry question, bounded motions or coincident limiting velocities. [Diacu’s 1988 result](https://doi.org/10.1007/BF01235539) concerns the size of sets of initial conditions. Here the choices being counted are the masses.

## Check the proof

In the [Wintner directory](../../README.md), use Bash, Elan with the [pinned Lean toolchain](../../lean-toolchain), and either `shasum` or `sha256sum`. The first build is shared with the [uneven-spacing paper](../README.md). The calculator extension is optional.

```bash
set -eo pipefail
lake exe cache get
lake env bash uneven/verify.sh | tee uneven.log
D=$(sed -n 's/^Output directory //p' uneven.log)
test -f "$D/UnevenAudit.olean"
lake env bash uneven/masses/verify.sh "$D"
```

The [second script](verify.sh) checks the [source inventory](Sources.sha256), compiles [33 additional modules](proof.list) against the 1,226 checked modules, runs the [declaration audit](PairedScan.lean) and replays [the combined proof](PairedAudit.lean) with Lean’s kernel. No simulation, search for a numerical polynomial or output of the calculator enters the proof.

Ryan Duff directed the research. OpenAI Codex developed the arguments, wrote the Lean proofs and prepared the paper. A separate AI-assisted review checked the statements and rebuilt and replayed the proofs. Human peer review remains open.
