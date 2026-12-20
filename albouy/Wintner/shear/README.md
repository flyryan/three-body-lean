# When the escape velocities lie on one line

[Read the 11-page paper](LineAtInfinity.pdf) · [Paper source](LineAtInfinity.tex) · [Symmetry theorem](Firth/Answer.lean#L58) · [Examples](Firth/Realize.lean#L75)

Imagine a plane that turns as the bodies escape. Every pair separates at a positive limiting speed. The final velocities, drawn as points, lie on one line. Can that happen without symmetry?

**Outside a finite set of shear values, no.** There must be four, five or seven bodies. Each body has a partner of the same mass on the other side of the center of mass, or sits at the center itself. One fixed pairing works for positions and velocities throughout the motion.

The result covers part of [Wintner’s question](https://arxiv.org/pdf/1305.3191#page=3). It concerns ordinary Newtonian motion in space for more than three bodies with positive masses and positive gravitational constant. We work on a connected open interval without collisions extending to arbitrarily late times. At every sufficiently late time the positions are coplanar, but the relative positions do not stay in a fixed plane. The limits of position divided by time exist and are all different.

## The three mass patterns

* Four bodies form two equal-mass pairs. The pairs can have different masses.
* Five bodies form two such pairs with an arbitrary positive fifth mass at the center.
* Seven bodies have six equal masses and a central mass equal to seven quarters of one of them.

For each of these lists, **every real shear** occurs in an example, even at the exceptional values below. The proof constructs an ordinary solution on a future interval. It leaves the limiting speeds free and makes no claim about the past. The [all-shears equivalence](Firth/Realize.lean#L95) says these are precisely the lists that work for *every* shear. It leaves open what other lists might work at an individual exceptional shear.

## What to measure

Imagine computing the gravitational accelerations with the velocity points as positions. If no single factor converts all the velocity differences into the corresponding acceleration differences, the [earlier line theorem](../Beam/Motion.lean#L40) already gives the symmetry. Otherwise the velocity configuration is called **central**. In that case the constant offsets supply the extra information.

Write $`u_i`$ for the limiting velocities and $`F_i(u)`$ for those accelerations. The [offset](../Horizon/Compare.lean#L39) is the constant part left after subtracting a linear term and a logarithmic correction. [These limits exist](../Horizon/Separate.lean#L67).

$$
b_i=\lim_{t\to\infty}\big(q_i(t)-t u_i+F_i(u)\log t\big).
$$

Subtract one reference body’s velocity and offset from every row. Choose perpendicular unit axes with the first along the velocity line. In the [right frame](Firth/Picture.lean#L63) the relative velocities and offsets are

$$
\begin{aligned}
u_i-u_0&=(X_i,0,0),\\
b_i-b_0&=(\alpha X_i+\beta Y_i,Y_i,\gamma X_i).
\end{aligned}
$$

Here $`\gamma>0`$. The **shear** $`\beta`$ measures how the offset along the velocity line changes with the transverse coordinate $`Y_i`$ after removing the part proportional to $`X_i`$. Reversing the transverse axis changes its sign, which has no effect on the test.

## The finite test

For $`n`$ bodies, take the first $`n(n-1)/2`$ Taylor coefficients at $`z=0`$, starting with the constant term, of

$$
\big((1+\beta z)^2+z^2\big)^{-3/2}.
$$

If none vanishes, [central inversion follows](Firth/Answer.lean#L58). Each coefficient is a [nonzero polynomial](Strait/Polynomial.lean#L70) in the shear. The first three are $`1`$, $`-3\beta`$ and $`6\beta^2-3/2`$. Thus shears $`0`$ and $`\pm 1/2`$ already show why some tests give no answer. A zero does not prove asymmetry.

For **four equally spaced velocities**, a [separate proof](../steps/README.md) covers every shear. In velocity order the masses must match at the two ends and at the two interior points. With [algebraically independent mass ratios](../uneven/README.md), no spacing permits a turning plane. The [calculator](../uneven/README.md#run-the-calculator) also covers some unequal gaps for rational data. Where it leaves a central diagram undecided, the offset test above still restricts any asymmetric example to an exceptional shear.

## How the result was checked

Use Bash, Elan and either `sha256sum` or `shasum`. Start in the [Wintner package](../README.md) with its [pinned toolchain](../lean-toolchain).

```bash
set -e
lake exe cache get
lake env bash shear/verify.sh
```

The [script](verify.sh) checks the [source hashes](Sources.sha256), compiles 406 modules in a new directory, scans the declarations for axioms and runs a fresh kernel replay. No previous build is needed. The [obstruction](Firth/Answer.lean#L30) locates the possible exceptions. The [mass test](Firth/Realize.lean#L84) assumes a shear outside that finite set.

An optional [exact calculation](firth_check.py) uses a different time coordinate to check sample coefficients and signs. Run `python3 shear/firth_check.py` from the same directory with Python 3.10 or later. This exercise supplies no input to Lean.

Ryan Duff directed the research. OpenAI Codex developed the arguments, wrote the proofs and prepared the paper. A separate AI-assisted review rebuilt the proofs, inspected the statements, repeated the kernel replay and tested the calculations independently. The proofs use only Lean’s standard axioms. Human peer review remains open.
