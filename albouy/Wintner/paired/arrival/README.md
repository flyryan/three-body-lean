# Which four masses can turn the plane?

[Mass criterion](ParabolicEscape/Answer.lean#L20) · [Example in Newtonian coordinates](ParabolicEscape/Example.lean#L18) · [Check the proof](#reproduction) · [Symmetry theorem](../README.md) · [Project](../../../../README.md)

**Choose the pair of bodies that will share a limiting velocity. The other two masses must be equal, and that is enough.** The masses in the chosen pair can differ by any factor. For example, take masses 1, 100, 3, 3. The first two can share a limiting velocity while the other two move off in different directions. Making the last mass 4 rules out this kind of motion.

## What is being prescribed

Fix four labels $`o,i,j,k`$, positive masses and a positive gravitational constant. Ask for a collision-free Newtonian motion in three dimensions on some future interval $`t>T`$ with these properties.

* Divide each position by time. The four results approach three points forming a triangle. Bodies $`o,i`$ approach the same vertex in this picture.
* The four positions are coplanar at every sufficiently late time.
* No one nonzero vector is perpendicular to all relative positions throughout the interval. Thus a plane may translate, but translation alone does not count as turning.

[The equivalence](ParabolicEscape/Answer.lean#L20) says such a motion exists exactly when $`m_j=m_k`$. The [previous theorem](../Tern/Answer.lean#L34) proves necessity. Below we construct a motion with those masses. A half-turn about a fixed axis exchanges $`j,k`$ even as their common plane with the first pair turns.

This is a result about one part of [Wintner’s question](https://arxiv.org/pdf/1305.3191#page=3). This construction chooses the triangle and the start of the interval. A [further result](../triangles/README.md) allows any prescribed triangle that is isosceles at the shared vertex. It gives no guarantee about the past, a specified launch or a general four-body motion. We can also [prescribe the angular momentum](../rotor/README.md) on each eligible line.

## A concrete picture

In the example, both velocity and position divided by time have the following limits.

| Body | Limit |
| --- | --- |
| $`o,i`$ | $`(0,0,0)`$ |
| $`j`$ | $`(1,\sqrt 2,0)`$ |
| $`k`$ | $`(1,-\sqrt 2,0)`$ |

The slower pair still separates. Its distance grows like a constant times $`t^{2/3}`$. The last coordinate of body $`j`$ tends to **one**. This small offset is how we can see that the plane turns. The limiting triangle would force any fixed plane normal to be vertical, yet the height difference between $`j`$ and $`k`$ tends to two.

## Building the motion

Absorb gravity into the masses, writing $`a=Gm_o`$, $`b=Gm_i`$, $`c=Gm_j=Gm_k`$ and $`M=a+b`$. Use the following five coordinates, grouped into a vector $`Q=(r,x,X,y,z)`$.

| Body | Position |
| --- | --- |
| $`o`$ | $`(x,0,0)`$ |
| $`i`$ | $`(x+r,0,0)`$ |
| $`j`$ | $`(X,y,z)`$ |
| $`k`$ | $`(X,-y,-z)`$ |

The [Newton equations](ParabolicEscape/Forces.lean) reduce to

$$
Q''=r^{-2}D+F(Q),
$$

where $`D=(-M,b,0,0,0)`$. Put $`d=X-x`$, $`e=d-r`$ and $`g_u=(u^2+y^2+z^2)^{-3/2}`$. Write $`L=a g_d+b g_e+c g_0/4`$. The five components of the [regular force](ParabolicEscape/System.lean) are

$$
\begin{aligned}
 F_0 &= 2c(eg_e-dg_d),\\
 F_1 &= 2c d g_d,\\
 F_2 &= -a d g_d-b e g_e,\\
 F_3 &= -yL,\qquad F_4=-zL.
\end{aligned}
$$

The factor $`1/4`$ comes from the distance between the two single bodies. Doubling a displacement multiplies the cube of its length by eight.

### Choosing the angle

Let $`K>0`$ satisfy $`2K^3=9M`$. Use

$$
\begin{aligned}
 U&=(0,0,1,\sqrt 2,0),\\
 A&=(K,-bK/M,0,0,0),\\
 B&=(0,0,0,0,1),\\
 Y&=F(U).
\end{aligned}
$$

The term $`Kt^{2/3}`$ solves the leading equation for the pair distance. The two axial displacements in $`A`$ keep the center of that pair fixed. We chose $`\sqrt 2`$ because the derivative of $`u(u^2+2)^{-3/2}`$ at one is zero. Thus an infinitesimal shift along $`A`$ leaves each axial force unchanged to first order. The derivatives of the two transverse attractions cancel by mass weighting. Together these facts give [the key cancellation](ParabolicEscape/Silent.lean) $`DF(U)A=0`$.

### Solving from infinity

Change variable to $`s=t^{-1/6}`$. We look for a continuous function $`h`$ bounded by one in the maximum norm near $`s=0`$. Set

$$
\begin{aligned}
 S(t)&=tU+t^{2/3}A\\
       &\quad-(\log t)Y+B,\\
 Q(t)&=S(t)+s^3h(s).
\end{aligned}
$$

Here $`S(t)`$ denotes the leading vector. Write $`P=s^6 Q`$ and let $`h_0`$ denote the first component of $`h`$. Since $`Y_0=0`$, we get $`s^4 r=K+s^7 h_0`$. Subtract the acceleration of the leading vector from the force and divide by $`s^{15}`$. By homogeneity of the force the two remaining terms are

$$
\begin{aligned}
 H_1 &= \frac{(K+s^7h_0)^{-2}-K^{-2}}{s^7}D,\\
 H_2 &= \frac{F(P)-F(U)}{s^3}.
\end{aligned}
$$

Both extend continuously to zero. For the first, cancel the factor $`s^7`$ by [subtracting the fractions](ParabolicEscape/Pair.lean). Its limiting Lipschitz constant in $`h`$ is $`2M/K^3=4/9`$. For the second, $`P-U=s^2 A+o(s^3)`$. The derivative cancellation and a second-order Taylor estimate give $`H_2\to0`$. Changing $`h`$ enters $`P`$ with factor $`s^9`$, so the Lipschitz constant of this term tends to zero.

On a sufficiently short interval from zero, the two [checked Lipschitz bounds](ParabolicEscape/Uniform.lean) are $`19/40`$ and $`1/40`$. The sum $`H=H_1+H_2`$ of the two terms has norm at most $`3/4`$ on the unit ball. Define the weighted integral

$$
 J_n f(s)=\int_0^1 u^n f(su)\thinspace du.
$$

The equation for the remainder is $`h=36 J_2 J_8 H`$. Each integral has norm at most $`1/(n+1)`$. The map therefore takes the closed unit ball of continuous functions into itself and contracts by a factor at most $`2/3`$. Its [fixed point](ParabolicEscape/Correction.lean) gives an actual solution. Indeed, differentiating the weighted integrals for positive $`s`$ gives velocity correction $`-6s^9 J_8 H`$ and acceleration correction $`s^{15}H`$. This last step [does not assume](ParabolicEscape/Remainder.lean) differentiability of the unknown function.

Finally $`r>0`$ and $`y>0`$ for large times, so all four bodies are distinct. Their instantaneous plane has normal $`(0,z,-y)`$. The limits of $`y/t`$ and $`z`$ give the turning motion described above. The [physical example](ParabolicEscape/Example.lean) gives it for any assignment of the four labels.

## Reproduction

From the repository root, with Elan, Bash and either `sha256sum` or `shasum`, build the [symmetry theorem](../README.md#reproduction) once.

```sh
cd albouy/Wintner
lake exe cache get
lake env bash paired/verify.sh
```

Use the actual directory printed by the last command in place of the example below. The axis check is optional and separate.

```sh
lake env bash paired/arrival/verify.sh build/paired.ABCDEFGH
python3 -IB paired/arrival/arrival_check.py
```

The [extension script](verify.sh) checks the [hashes](Arrival.sha256) and the sources of that build. It compiles [33 more modules](additions.list), including two from the original Wintner package, audits all 440 modules and runs a fresh transitive kernel replay. The [Python check](arrival_check.py) is optional. It tests the forces at 240 rational inputs varying the configuration, masses and gravity, rejects 720 deliberate changes and checks the angle and integral formulas. The proof uses no numerical trajectory or Python output.

The Lean audit covered 7,398 exported constants including 2,826 named theorems. The only axioms found were propositional extensionality, classical choice and quotient soundness.

Ryan Duff directed the research. OpenAI Codex developed and formalized the argument. A separate AI-assisted review checked the statement, rebuilt the sources and replayed the proof. These checks do not constitute human peer review. No priority claim is made.
