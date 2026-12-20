# Angular momentum on a turning plane

[Read the six-page paper](TurningRate.pdf) · [Editable source](TurningRate.tex) · [One-time test](Rotor/Answer.lean#L15) · [Turning rate](Rotor/Motion.lean#L16) · [Reproduction](#reproduction)

**How fast can the plane turn?** Four bodies escape under Newtonian gravity. Two approach the same velocity. In velocity space the four bodies give three points, which we assume form a triangle. We ask for a motion in which the bodies stay coplanar and the plane changes orientation.

Start with [the velocity test](../triangles/README.md). Call the bodies with the shared velocity 0 and 1. Subtract that velocity from the velocities of bodies 2 and 3 to get $`P`$ and $`Q`$. We need $`m_2=m_3`$ and $`|P|=|Q|`$.

**The angular momentum about the center of mass must lie on one of two perpendicular lines.** The origin is excluded. All other points on each eligible line occur.

* **Half-turn.** Any nonzero multiple of $`P+Q`$ works. The half-turn fixes bodies 0 and 1 and exchanges 2 and 3.
* **Reflection.** Any nonzero multiple of $`P-Q`$ works if $`m_0=m_1`$. Reflection exchanges both pairs.

These are symmetries of the centered positions and velocities throughout the interval. Specifying the angular momentum at one time [determines the type](Rotor/Criterion.lean#L61).

## The turning law

Let $`d`$ be the unit vector along the indicated sum or difference, with that sign. Write $`P=ad+wf`$ with $`a,w>0`$ and $`f`$ a perpendicular unit vector. Put $`n=d\times f`$. If $`y=q_2-q_0`$, the normal

$$
N=\frac{d\times y}{|d\times y|}
$$

exists at every time. Its derivative is $`\dot N=\omega\, d\times N`$. For a constant $`J=(d\times y)\cdot\dot y\ne0`$,

$$
\omega=\frac{J}{|d\times y|^2},
\qquad t^2\omega\to\frac{J}{w^2}.
$$

The angular momentum is $`\mu Jd`$, with $`\mu=2m_2`$ for a half-turn and $`\mu=2m_0m_2/(m_0+m_2)`$ for a reflection. [Every nonzero signed limit](Rotor/Answer.lean#L49) occurs in each eligible case while fixing the masses, gravity and all four velocities.

The plane never stops turning at any finite time in the interval. Its orientation tends to a limit. More precisely,

$$
t(N-n)\to\frac{J}{w^2}f,\qquad
y\cdot n\to-\frac{J}{w}.
$$

So the height of body 2 relative to body 0 in the limiting normal direction tends to a **nonzero** constant. The [construction](Rotor/Law.lean#L33) uses that height to prescribe the angular momentum.

## An example

Take masses $`(1,1,3,3)`$, shared velocity zero, $`P=(2,1,0)`$ and $`Q=(2,-1,0)`$. Both symmetries allow the same limit $`t^2\omega\to1`$ on different motions. The half-turn gives angular momentum $`(6,0,0)`$. The reflection gives $`(0,6,0)`$. Doubling the mass of body 1 rules out the reflection and leaves the half-turn.

## What is assumed

Use any positive masses and positive gravitational constant in three dimensions. The [existence test](Rotor/Answer.lean#L15) asks for an ordinary collision-free Newtonian solution on **some future ray** $`t>T>0`$ with both $`q_i(t)/t`$ and $`\dot q_i(t)`$ tending to the prescribed vectors. The bodies are coplanar at each time, but no single nonzero vector is perpendicular to all pair differences for the whole interval.

[The necessary conditions](Rotor/Criterion.lean#L13) need only the position limits $`q_i(t)/t`$ and eventual coplanarity on a connected open ordinary interval containing a future ray. The exclusion of a fixed plane still applies on the interval. The conclusions about the symmetry and rate then hold on the whole interval.

This treats one case of [Wintner’s question](https://arxiv.org/pdf/1305.3191#page=3). It leaves other velocity patterns, prescribed initial conditions and the past of the constructed motions open. See [the symmetry argument](../README.md) and [the velocity construction](../triangles/README.md) for the two earlier steps.

## Reproduction

Start with the [pinned Wintner environment](../../lean-toolchain), Bash, Elan and either `sha256sum` or `shasum`. Run the [four commands for the velocity triangle](../triangles/README.md#reproduction), including the determinant proof. Keep all four output directories. In `albouy/Wintner`, use their actual names in place of the examples below.

```sh
P=build/paired.ABCDEFGH
A=build/arrival.ABCDEFGH
T=build/triangles.ABCDEFGH
D=build/determinant.ABCDEFGH
lake env bash paired/rotor/verify.sh "$P" "$A" "$T" "$D"
```

The [verification script](verify.sh) checks the [input hashes](Rotor.sha256), compares the source copies in the prerequisite builds, compiles the [18 additional modules](additions.list) and runs a fresh transitive Lean kernel replay. The [axiom audit](Inspect.lean) covers 491 modules, including the 472 from the velocity theorem and the [determinant proof](../triangles/ProbeAlways.lean). It found only propositional extensionality, classical choice and quotient soundness across 7,866 exported constants, including 3,083 named theorems.

An [optional arithmetic test](rotor_check.py) takes Python 3.10 or later and only the standard library.

```sh
python3 -IB paired/rotor/rotor_check.py
```

It checks angular momentum, accelerations and normal derivatives on 216 rational configurations, tests 5,184 relabelings and checks 432 signed rescalings. None of these numerical examples is an input to the proof.

Ryan Duff directed the research. OpenAI Codex developed the arguments, wrote the paper and formalized the proofs. A separate AI-assisted review checked the statements and rebuilt and replayed the proofs. The work awaits human peer review. We make no claim of priority.
