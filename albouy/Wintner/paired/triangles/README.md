# Which velocity triangles allow a turning plane?

[Read the eight-page paper](LimitingTriangle.pdf) · [Editable source](LimitingTriangle.tex) · [Lean theorem](VelocityTriangle/Choice.lean#L30) · [Reproduction](#reproduction)

**Place one point for each limiting velocity.** Two of the four bodies share a point. If the three distinct points form a triangle, we can tell exactly when the bodies can stay coplanar while their plane turns.

1. The bodies at the two single vertices must have equal masses.
2. The two sides from the shared vertex must have equal lengths.

These conditions are sufficient. The triangle can even be equilateral. Both masses at the shared vertex are free. Requiring the reflection below adds one more equality.

**Have six squared relative speeds?** The [velocity diagram test](../../diagram/README.md) covers this triangle and four distinct noncentral points. It also checks whether those speeds fit a planar drawing.

**How fast does the plane turn?** For the same triangle we can [prescribe the angular momentum](../rotor/README.md) on one or two lines. The angular speed falls like the inverse square of time. Its leading coefficient is free.

## An example

Take the common velocity to be zero. Give the other two bodies the limiting velocities $`(2,1,0)`$ and $`(2,-1,0)`$. Both are the same distance from zero.

| Masses in this order | Possible symmetries |
| --- | --- |
| 1, 100, 3, 3 | Half-turn only |
| 1, 1, 3, 3 | Either type, on different motions |
| 1, 1, 3, 4 | Neither |

Change the last velocity to $`(2,-2,0)`$ and the triangle fails the second test. None of the three lists then admits such a motion.

## Precise scope

Take four labels $`o,i,j,k`$, positive masses and positive gravity. Prescribe all four vectors $`u_\ell`$. Assume $`u_o=u_i`$ and that the two differences $`u_j-u_o`$ and $`u_k-u_o`$ are linearly independent.

The [existence criterion](VelocityTriangle/Required.lean#L49) concerns an ordinary, collision-free Newtonian solution in three dimensions on **some** future interval $`t>T>0`$. At each time the four bodies lie in a plane. No fixed nonzero vector is perpendicular to all relative positions throughout the interval. A common translation or drift makes no difference. The construction gives both limits

$$
\frac{q_\ell(t)}t\to u_\ell,
\qquad \dot q_\ell(t)\to u_\ell .
$$

The [necessity proof](VelocityTriangle/Mode.lean#L30) needs only the first limit and coplanarity at sufficiently late times. It applies throughout a connected open collision-free interval containing a future ray. We do not prescribe an initial configuration or a past history. The general [question of Wintner](https://arxiv.org/pdf/1305.3191#page=3) includes cases outside this theorem, such as two pairs of equal limiting velocities and bounded motion.

## What one snapshot reveals

The [symmetry theorem](../README.md) supplies a fixed direction along the line through $`o,i`$. In the center-of-mass frame a single operation preserves the positions and velocities for the entire interval. To tell which operation applies, compare the edge from $`o`$ to $`i`$ with the edge from $`k`$ to $`j`$.

* **Perpendicular edges** mean a half-turn about the first direction. It fixes $`o,i`$ and exchanges $`j,k`$.
* **Parallel edges** mean reflection in the plane perpendicular to the first direction. It exchanges both pairs, so $`m_o=m_i`$ too.

The [two edge tests](VelocityTriangle/Sides.lean) are exclusive even when all four masses agree. When both types are possible for the same velocities, each occurs on a different motion.

There is a further consequence. Let $`e=q_i-q_o`$ and $`p=q_j-q_o`$. At **every** time,

$$
(e\times p)\cdot\dot p\ne0 .
$$

If this determinant vanished, symmetry would put all the relative positions and velocities in one plane at that instant. Uniqueness would keep that orientation fixed. The [determinant proof](ProbeAlways.lean) therefore rules out even a momentary lineup of these three bodies. For a unit normal $`N`$ along $`e\times p`$, differentiating $`N\cdot p=0`$ gives $`\dot N\cdot p\ne0`$. The plane never stops turning.

## How the construction works

The [earlier construction](../arrival/README.md) chose a particular angle that canceled a term in the force. Here the angle is given. We take the perpendicular directions of the sum and difference of the two sides from the shared vertex. In this frame both symmetries reduce the physical equations to the same form. The pair at the shared vertex separates like $`Kt^{2/3}`$ while all other distances grow linearly.

The missing term is of order $`t^{-7/3}`$ in acceleration. Adding a multiple of $`t^{-1/3}`$ to the separation alone cannot correct it. A [logarithmic term](VelocityTriangle/Resonance.lean#L36) of order $`t^{-1/3}\log t`$ allows us to match the force at every angle. We then solve for the smaller remainder by a contraction. An offset perpendicular to the limiting velocity triangle ensures that the plane turns.

The [paper](LimitingTriangle.pdf) gives the equations for both constructions and the estimates. See [the solution in five coordinates](VelocityTriangle/Solution.lean), [the half-turn](VelocityTriangle/Aim.lean) and [the reflection](VelocityTriangle/Transverse.lean) for the formal steps.

For general escape with prescribed asymptotic data, see [Polimeni and Terracini, Theorem 1.8](https://doi.org/10.1007/s00222-024-01289-7) and [Wu, Theorem 3](https://arxiv.org/pdf/2606.11509#page=4). The additional constraints here are coplanarity, a changing orientation and a specified symmetry of the labels.

## Reproduction

Use Elan, Bash and either `sha256sum` or `shasum`. From the repository root, start with the [pinned Wintner environment](../../lean-toolchain).

```sh
cd albouy/Wintner
lake exe cache get
lake env bash paired/verify.sh
```

Use the actual directory printed by that command in place of `build/paired.ABCDEFGH`. Use the directories printed by the next two commands in the same way.

```sh
P=build/paired.ABCDEFGH
lake env bash paired/arrival/verify.sh "$P"
A=build/arrival.ABCDEFGH
lake env bash paired/triangles/verify.sh "$P" "$A"
T=build/triangles.ABCDEFGH
lake env bash paired/triangles/determinant.sh "$P" "$A" "$T"
```

The [triangle check](verify.sh) verifies the [sources](Triangles.sha256), adds [32 modules](additions.list) to the 440 in the previous build and runs a fresh transitive Lean kernel replay. Its audit covered 7,664 exported constants, including 2,975 named theorems. The [separate check](determinant.sh) replays the determinant proof with the same prerequisites. Only propositional extensionality, classical choice and quotient soundness were found.

An optional [Python check](triangles_check.py) needs Python 3.10 or later and only the standard library.

```sh
python3 -IB paired/triangles/triangles_check.py
```

It compares the reduced accelerations with the Newton sums at 864 rational configurations, rejects 2,592 deliberate errors, and checks the remainder algebra at 864 inputs and the integral formula on 128 monomials. The formal proof uses no data from these checks.

Ryan Duff directed the research. OpenAI Codex developed the argument, wrote the draft and formalized the proof. A separate AI-assisted review contributed the determinant proof and independently checked the construction. The work awaits human peer review. We make no claim of priority.
