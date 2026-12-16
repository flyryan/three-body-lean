# The escaping body can start in the closest pair

[Two examples](#two-examples) · [The test](#the-test) · [Choosing the length](#choosing-the-length) · [Comparison with Griffith](#comparison-with-griffith) · [Lean audit](AuditWork.md)

Put three equal masses on a line. B and C start one unit apart and at rest. A starts just three quarters of a unit from C and moves away at speed 2.5. Take the gravitational constant to be one.

**A escapes forever. B and C stay less than 1.05 units apart and collide repeatedly.** A was initially closer to C than B was. A test that starts by picking the closest pair would have picked the wrong two bodies to stay together.

The proof uses one observation. It asks how strongly B and C could pull A back if they stayed within a proposed distance of each other. Then it uses conservation of energy to show that they stay within that distance. The same arrangement of B and C gives the worst case in both calculations.

This test works for any positive masses in three dimensions. The pair may collide. For a test that rules out later collisions, see [the angular momentum bound](Escape.md). For an automatic search using simpler comparisons, see [the program](Bounded.md).

## Two examples

All entries are exact. The positions and velocities are listed in order A, B, C along the same line. Each mass is one.

| | A starts in the closest pair | Both margins are zero |
| --- | --- | --- |
| Gravitational constant | 1 | 245/968 |
| Positions | 5/4, −1/2, 1/2 | 7/4, −1/2, 1/2 |
| Velocities | 5/2, 0, 0 | 1, −25/132, 25/132 |
| Upper bound on the separation of B and C | 21/20 | 14/11 |
| What a stricter check misses at launch | [Every length in the simpler test fails](../ThreeBody/SpatialEscapeImprovement.lean#L47) | [Every length with strict energy comparisons fails](../ThreeBody/SpatialEscapeEquality.lean#L48) |

**First example.** The proof still works if A starts faster. For every speed $`v\ge 5/2`$, write $`R`$ for A’s distance from the midpoint of B and C and $`d`$ for its distance to the nearer of the two. [Lean gives these bounds](../ThreeBody/SpatialEscapeWindows.lean#L30) for every $`t\ge0`$.

```math
\begin{aligned}R(t)&\ge\frac54+\frac{16}{25}t,\\ d(t)&\ge\frac{29}{40}+\frac{16}{25}t.\end{aligned}
```

Every open interval of length three starting at or after time two [contains a collision of B and C](../ThreeBody/SpatialEscapeWindows.lean#L48). The [energy](../ThreeBody/SpatialEscapeClose.lean) is $`v^2/3-61/21`$. The same proof covers negative energy at $`5/2`$, zero at $`\sqrt{61/7}`$ and positive energy at $`3`$.

**Second example.** B and C initially move apart. At exactly the [best length](../ThreeBody/SpatialEscapeExactData.lean#L69), both energy comparisons in the test below are [equalities](../ThreeBody/SpatialEscapeEquality.lean#L35). A still escapes at a positive rate. The [speed bound](../ThreeBody/SpatialEscapeEquality.lean#L71) gives $`R(t)\ge 7/4+v_0t`$ for some $`v_0>0`$ and all future times. A [finite-distance argument](../ThreeBody/SpatialImprintWindow.lean#L34) shows that A reaches distance 5/2 by time 1. Every open interval of length eight starting at or after **time 1** [contains a collision of B and C](../ThreeBody/SpatialImprintWindow.lean#L42). Around any one positive-time collision [seven exact quantities determine the whole motion](OneGraph.md#an-observation-window-you-can-predict).

## The test

Let $`a,b,c`$ be the masses of A, B, C. Use energy $`E`$ in the center-of-mass frame. At time $`T`$ measure the separation $`r`$ of B and C, the distance $`R`$ from A to their center of mass and the radial speed $`u=\dot R`$. The last two measurements still make sense when B and C meet.

```math
\begin{aligned}\alpha&=\frac{\min(b,c)}{b+c},&\beta&=1-\alpha,\\\Gamma&=G(a+b+c),& \mu&=\frac{a(b+c)}{a+b+c},\\ S&=\mu\Gamma,& J&=Gbc.\end{aligned}
```

Choose a proposed upper bound $`L`$ for the pair distance. Put

```math
\begin{aligned}U(R,L)&=\frac{\alpha}{R-\beta L}+\frac{\beta}{R+\alpha L},\\ K&=u^2-2\Gamma U(R,L).\end{aligned}
```

**Sufficient conditions for permanent escape** [in Lean](../ThreeBody/SpatialEscapeBorder.lean#L27)

```math
\begin{gathered}r < L,\quad\beta L < R,\quad u>0,\\ K\ge0,\quad E+\frac{J}{L}\le\frac{\mu K}{2}.\end{gathered}
```

Then the [regularized motion](Spatial.md) exists at every future time. There is a speed $`v_0>\sqrt K`$ such that for all $`t\ge T`$,

```math
\begin{gathered}r(t) < L,\quad \dot R(t)>v_0,\\ R(t)\ge R+v_0(t-T),\\ \min(AB(t),AC(t))\\ \ge R-\beta L+v_0(t-T).\end{gathered}
```

Here $`AB(t)`$ and $`AC(t)`$ denote distances. The [positive gain](../ThreeBody/SpatialEscapeGain.lean#L37) matters when $`K=0`$. If both energy comparisons are strict, [the explicit choice](../ThreeBody/SpatialEscapeLaunch.lean#L33) $`\sqrt K`$ already gives positive lower bounds without computing the gain.

For $`E<0`$ one simple choice is $`L=J/(-E)`$. The last inequality follows from $`K\ge0`$. The three geometric and direction conditions still have to hold.

## Why it works

**Find the strongest possible pull.** Keep $`R`$ fixed and allow $`r\le L`$. Both the binding of A to the pair and the magnitude of A’s acceleration relative to the pair’s center have [simultaneous upper bounds](../ThreeBody/SpatialEscapeBounds.lean#L43).

```math
\begin{gathered}G a\left(\frac{b}{AB}+\frac{c}{AC}\right)\le S U(R,L),\\ \|\ddot z\|\le\Gamma\left(\frac{\alpha}{(R-\beta L)^2}+\frac{\beta}{(R+\alpha L)^2}\right).\end{gathered}
```

Here $`z`$ points from the pair’s center of mass to A. Each squared distance is affine in the cosine of the angle between the two relative position vectors. Convexity bounds the weighted reciprocals and inverse squares by their values at the two ends of that angle range. Comparing the ends and increasing $`r`$ to $`L`$ gives the bounds. [One arrangement attains both](../ThreeBody/SpatialEscapeExact.lean#L30). Put the three bodies on a line with the lighter member of the pair nearer A, and separate B and C by $`L`$. This is an instantaneous maximum over the allowed positions.

**Track the speed.** The bracket in the force bound equals $`-\partial_R U`$. The change in direction of $`z`$ contributes a nonnegative term to $`\ddot R`$. Therefore $`K(t)=\dot R(t)^2-2\Gamma U(R(t),L)`$ cannot decrease during outward travel inside the bound. In fact [it increases immediately](../ThreeBody/SpatialEscapeStrict.lean#L53) because $`r<L`$. This is why both energy comparisons may be equalities.

**Keep the pair inside.** At a hypothetical first time $`r=L`$ the kinetic energy is at least $`\mu\dot R^2/2`$. Subtracting the binding just estimated gives $`E\ge\mu K(t)/2-J/L`$. The strict gain contradicts this. [The continuation argument](../ThreeBody/SpatialEscapePropagation.lean) keeps the radial speed positive and the pair inside the bound. The positive distance from A rules out a triple collision, so [the proof extends to all future times](../ThreeBody/SpatialEscapeExit.lean#L76).

## Choosing the length

The two energy comparisons [reduce to one](../ThreeBody/SpatialEscapeMinimum.lean#L56). The available radial kinetic energy $`\mu u^2/2`$ must be at least

```math
H(L)=S U(R,L)+\max\{0,E+J/L\}.
```

A small $`L`$ can make the term $`J/L`$ expensive. A large $`L`$ can bring one member of the pair too close to A. There is a [unique best choice](../ThreeBody/SpatialEscapeMinimum.lean#L48) for this family of comparisons.

Find the [unique root](../ThreeBody/SpatialEscapePolynomial.lean#L68) $`0<\lambda<1/\beta`$ of

```math
\begin{gathered}S\alpha\beta\lambda^2\big((1+\alpha\lambda)^2-(1-\beta\lambda)^2\big)\\=J(1-\beta\lambda)^2(1+\alpha\lambda)^2.\end{gathered}
```

Only the mass ratios enter the root. Use $`L_*=\lambda R`$ for nonnegative energy. For negative energy use the smaller of $`\lambda R`$ and $`J/(-E)`$. The quartic comes from differentiating $`S U+J/L`$. On the other branch $`S U`$ increases with $`L`$.

There is a catch. What if $`r\ge L_*`$, so this choice is inadmissible? The energy at the actual separation bounds the available radial kinetic energy by $`H(r)`$ whenever any larger cutoff fits geometrically. Beyond $`L_*`$ the threshold rises strictly. No larger cutoff can pass. Thus [one choice works if and only if any length works](../ThreeBody/SpatialEscapeMinimum.lean#L89) on a physical trajectory. This does not give a necessary condition for escape at the initial instant. Looking later can change the answer. [At some observation time](../ThreeBody/SpatialEscapeComparison.lean#L63), even the strict optimized test succeeds exactly for the [bounded-pair outcome](Bounded.md).

## Comparison with Griffith

J. S. Griffith already used radial speed and the distance from the pair’s center in [*Conditions for Escape and Retention*, pp. 186–189](https://doi.org/10.1017/S007418090007056X). In particular, page 188 treats the equal-mass force maximum by looking along the line of centers. The following comparison concerns the **general series estimate on page 187**.

Remove the common factor $`\Gamma`$ from the integrated force allowance on that page. At the same positive $`L`$ and $`R>\beta L`$ the resulting expression is

```math
\begin{gathered}\frac{1}{R}+\frac{\alpha(\beta L)^2}{R^2(R-\beta L)}\\+\frac{\beta(\alpha L)^2}{R^2(R-\alpha L)}.\end{gathered}
```

[Expanding our expression](../ThreeBody/SpatialEscapeSeries.lean) changes only the last denominator, to $`R^2(R+\alpha L)`$. This gives a [strictly smaller allowance](../ThreeBody/SpatialEscapeSeries.lean#L55) at the same inputs. Lean also proves [an improvement over the simpler shifted-distance test](../ThreeBody/SpatialEscapeComparison.lean#L48) in this repository, including its pair constraint.

These comparisons have different scopes. The first concerns two formulas. The second compares sufficient conditions for the dynamics. The closest-pair example also differs from the construction in [Marchal, Yoshida and Sun’s abstract](https://doi.org/10.1016/0094-5765(84)90082-1), which uses the two nearest bodies as the pair. Earlier tests can use other information such as angular momentum. [The literature comparison](References.md#conditions-for-escape) remains open beyond the specific formulas checked here.

## Reproduction

After installing the [pinned Lean toolchain and libraries](Verification.md), run

```sh
lake build ThreeBody.SpatialEscapeEquality
lake env leanchecker --fresh ThreeBody.SpatialEscapeEquality
```

The last module imports both examples, the comparison and the general proof. The [audit](AuditWork.md) links each statement to its source. No numerical trajectory or assumption about later pair separation is required.
