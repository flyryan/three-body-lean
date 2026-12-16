# Can every prescribed sequence of lineups occur?

[Subject index](README.md#exact-lineups-and-close-approaches) · [Reader’s guide](../LineupSequences.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

The proposed answer to [Question 4](https://arxiv.org/pdf/1412.2263#page=17) relies on [the passage argument](spin_matching.md) and its uniform control at the joins. The [Lean proof about a first lineup](../FirstAlignment.md) addresses a different question.

<details>
<summary>Definitions and results used below</summary>

* [A, B · Action, straight paths and the first lineup](collision_minimizers.md)
* [D · Dropping three bodies from rest](brake_map.md)
* [E · Two measurements of a direct launch](direct_pair.md)
* [F · First lineups for unequal masses](shape_rays.md)
* [G · Motion between two prescribed shapes and sizes](gram_arcs.md)
* [P · Returns near collision with unequal masses](unequal_returns.md)
* [AD · Near misses and the pair left behind](near_miss_law.md)
* [AM · Sensitivity at closest approach](turn_regularity.md)
* [AU · Limits of close passes with small angular momentum](spin_matching.md)
* [BA · Repeating orbits at zero angular momentum](zero_momentum_words.md)
* [NC · An interval with exactly two direct launches](negative_count.md)

</details>

A **syzygy** is an instant when the three bodies are collinear. In a collision-free orbit record the label of the body in the middle every time this occurs. Repetition matters. In the word 1123 the first body is in the middle twice before the second body takes its place.

[Moeckel and Montgomery, Theorems 1 and 2](https://arxiv.org/pdf/1412.2263#page=3) realize the reduced free homotopy classes at small nonzero angular momentum and equal or nearly equal masses. Their construction permits long blocks of repeated letters, called stutters. Adjacent identical letters can be cancelled in pairs to recover the desired reduced word. [Their Section 3, Question 4](https://arxiv.org/pdf/1412.2263#page=17) asks whether all extra stutters can be removed. We give a proposed affirmative answer to that question in the same mass and small-momentum regime. Our statement also permits prescribed stutters, including isolated short ones.

## Statement

Work with planar Newtonian motion of three labeled, positive masses, $`G>0`$, in the center-of-mass frame. At each Euler central configuration of unit mass radius, write $`U_i`$ for its potential and $`\lambda_i`$ for its unoccupied force eigenvalue, with $`i`$ the middle body. Define

```math
                         \mathcal A=\{i:8\lambda_i>9 U_i\}.
```

These constants only require a scalar polynomial root per ordering, as in Theorem B. At equal masses $`\lambda_i/U_i=12/5`$ for every ordering, so $`\mathcal A`$ is the full alphabet, also throughout a neighborhood of those masses. For arbitrary positive masses it contains at least two letters by Theorem F.

**Proposed theorem AV.** Fix negative energy $`h`$. There is a $`j_0>0`$ such that, for each prescribed signed angular momentum $`0<|j|<j_0`$, **every bi-infinite word over $`\mathcal A`$** occurs as the actual list of syzygies of a bounded, collision-free motion. Each syzygy is transverse. The orientation of the triangle immediately before a selected letter can be prescribed.

* Every even-length cyclic word occurs on a solution periodic modulo rotations, with precisely those crossings in one chosen return. An odd-length word repeated twice has this property. The empty word is realized by the rotating equilateral ellipse.
* The same $`j_0`$ works for every word and period length. The gaps between consecutive syzygies lie in a fixed positive compact interval. Every pair distance divided by mass radius is bounded below by a positive constant. The radius is bounded above, and its minimum between consecutive crossings is asymptotic to $`j^2/(2\kappa)`$ as $`j\to0`$, uniformly over the words constructed.

Here $`\kappa`$ is the potential at the unit equilateral triangle. A return need not be primitive. As usual periodic modulo rotations means both positions and velocities return up to the same planar rotation. The assertion is about the actual Newtonian time evolution, and makes no assumption about a rule for going through total collision. These realizing orbits do approach total collision as the momentum tends to zero. For a separate construction of reduced classes **at** zero angular momentum see Theorem BA.

The proof uses the following facts. A fixed-time family of ejections hits a chosen ordinary order of the line without any prior crossing. At fixed negative energy its radial data double back, so it is important to retain a parameter for duration. Two such families, one run backwards, meet at the line with nonzero intersection number. This supplies a segment with exactly one prescribed crossing. The rotating passage of Theorem AU lets us join these segments at positive radius. The intersection number tolerates the resulting small changes. The proof never requires nondegeneracy of an individual one-crossing orbit.

## First hits at fixed duration

Use the planar mass-orthonormal two by two Jacobi matrix $`X`$, $`R=\|X\|`$, $`D=\langle X,\dot X\rangle`$ and $`v=D/\sqrt R`$. Write $`U`$ for the positive potential, $`K`$ for kinetic energy. Fix one letter $`i\in\mathcal A`$. Represent its configurations on the line, modulo rotations, by

```math
                      X=R\,e\,c(\theta)^t,\qquad 0<\theta<\ell.
```

Here $`e`$ is a fixed physical unit vector and $`c`$ runs at unit speed along the corresponding arc of the unit circle in Jacobi index space. Overall reversal is absorbed in the physical rotation. The endpoints are the two neighboring binary configurations.

For each $`T>0`$, $`0\le\theta\le\ell`$, minimize $`\int_0^T(K+U)\,dt`$ from total collision to $`R=1`$ at the specified line configuration. There is a unique such ejection leaving collision in a specified oriented hemisphere. It remains in that hemisphere until arrival. We recall the reasons in some detail.

1. The direct method and interior collision avoidance give a minimizer. Reflection of a prefix at an ordinary line-up forces the entire orbit to be collinear if there is an interior line-up. Indeed the reflected path is still minimizing, so the normal velocities must vanish at the joining point. Any wholly collinear minimizer to the ordinary endpoint has the given ordering throughout and the corresponding Euler limit at collision. Its perpendicular variation near collision has a mode with form $`\int(f'^2-(2\lambda_i/(9U_i)+o(1))f^2/t^2)\,dt`$. This mode has compact tests of negative form because $`2\lambda_i/(9U_i)>1/4`$, as in Theorem B.
2. At either binary endpoint a wholly collinear minimizer is impossible for **any** masses. Rotate the Jacobi vector joining the colliding pair by a small fixed angle while keeping its exterior Jacobi vector unchanged. The zero initial condition and the terminal configuration are preserved. The pair is adjacent all along the open arc. As in the binary argument of Theorem D, the two exterior squared gaps move strictly toward each other with fixed weighted mean, so the potential decreases with unchanged kinetic energy.
3. For any arc full rank on its open interval the angular momentum vanishes from the collision asymptotics and

```math
       \dot X=XP,\qquad P=P^t,\qquad
       \dot P=-P^2-L(X),\qquad
       L(X)=\sum_a \frac{c_a b_a b_a^t}{|Xb_a|^3}.             \tag{AV1}
```

Here $`c_a>0`$ are the gravitational coefficients and $`Xb_a`$ the gaps. The comparison lemma of Theorem A gives uniqueness up to orthogonal equivalence, including at a terminal binary. The sign of the hemisphere fixes the remaining reflection. By Euler rigidity (AM1), the initial normalized limit is equilateral. At every ordinary terminal point the line is crossed transversely. Otherwise zero spin and zero area derivative force both normal velocities to vanish.

Write $`W(T,\theta)`$ and $`e(T,\theta)`$ for the action and energy. The minimizing paths, $`W,e`$ and terminal $`D`$ are continuous on each compact duration range, including the two binaries. For the value one may use the short connectors in (G2) and a small uniform retiming, then weak compactness for the opposite inequality. Uniqueness gives convergence on the interval with time normalized to unit duration. On any shorter ordinary interior interval this includes convergence of velocities by bounded acceleration, giving energy convergence. At a singular endpoint use

```math
                             2D=W+3eT                            \tag{AV2}
```

by the integrated virial identity. The dilation has a finite limit there. At ordinary endpoints there is ordinary smooth transport of the state from an interior time, so all components of terminal velocity are continuous as well.

## The two ends at fixed negative energy

There is exactly one parabolic duration $`T_p(\theta)`$, continuous and positive on the closed arc. The free-duration minimizer has zero energy. Conversely the duration comparison of Theorem A applies to any full-rank open arc of energy zero including a terminal binary. Compactness in duration follows from $`W\ge1/(2T)`$ and $`W\ge cT^{1/3}`$ together with bounded trials. At $`T=T_p`$ we have uniformly in the closed arc

```math
                     D\ \ge\ \sqrt{2\kappa}+\eta                  \tag{AV3}
```

for some $`\eta>0`$. Indeed $`v`$ increases from $`\sqrt{2\kappa}`$ at zero energy, strictly somewhere before any line-up. In the time $`dt=R^{3/2}d\tau`$ it has derivative $`\|(X/R)'\|^2/2`$. Use continuity and compactness.

Here is the estimate needed at the **other end**:

```math
 \liminf_{T\to\infty}\inf_\theta D(T,\theta)\ge-\sqrt{2\kappa},
       \qquad \sup_\theta D(T,\theta)\le-\eta'
                   \quad(T\text{ sufficiently large}),           \tag{AV4}
```

for some $`\eta'>0`$. Also $`e\to0`$ through negative values. The two estimates in (AV4) are uniform even when the endpoint approaches a binary as $`T`$ increases.

First (AV1) implies $`-I_2/(T-t)\preceq P(t)\preceq I_2/t`$ by testing a unit vector and using the scalar Riccati inequality. Thus $`D(T,\theta)\le1/T`$. Formula (AV2) and the lower bound for $`W`$ give $`e<0`$ for large $`T`$. A trial of action $`O(T^{1/3})`$ and $`|e|T\le W`$ give $`e=O(T^{-2/3})`$. By uniqueness of the parabolic duration the energy is negative throughout $`T>T_p`$.

Reverse the long arc so it starts at unit size. Its radius on the first unit of time is uniformly bounded. In fact on each subinterval of length $`s`$ the action is at most the kinetic action of the chord plus $`Cs^{1/3}`$ by (G2). Its kinetic action is at most the potential integral because $`e<0`$. The latter is at most $`Cs^{1/3}`$ by subtracting the chord bound on kinetic action. Hence the displacement is at most $`C's^{2/3}`$. The reversed logarithmic derivative in (AV1) consequently satisfies $`L\succeq c I_2`$ on $`(0,1)`$ since the gap covectors span. Integrating (AV1) back from 1 gives

```math
             P(s)\succeq -I_2/(T-1)+c(1-s) I_2 ,\quad 0 < s<1 .
```

Taking the limit of the reversed dilation at zero gives the second estimate of (AV4).

For the first estimate, prepend to this **reversed radius** a unit-duration scalar segment from 0 to 1, say $`s^{2/3}`$. Call the combined nonnegative scalar path $`b`$ on $`[0,T+1]`$. Its radial action for potential $`\kappa/b`$ exceeds the minimum from 0 to 0 in the same time by at most a uniform constant. Indeed the radial action of the main segment is at most $`W`$ because $`U\ge\kappa/R`$. To bound $`W`$, connect the unit endpoint to zero in unit time with bounded action, followed by the equilateral radial minimizer of duration $`T-1`$. The scalar minimum in duration $`s`$ is $`C_\kappa s^{1/3}`$ by scaling. Its path $`a`$ is the rectilinear Kepler ejection and return. This follows from its equation and convexity of the scalar action, or by direct minimization.

Uniform convexity of the kinetic term and convexity of $`1/b`$ give

```math
      \int_0^{T+1}|\dot b-\dot a|^2\,dt\le C,\qquad
      |b(t)-a(t)|\le C'\sqrt t .                                  \tag{AV5}
```

For example compare the two actions and that of their midpoint. The radial Kepler energy is negative, so $`a(t)^{3/2}\le(3/2)\sqrt{2\kappa}\,t`$. If the reversed initial $`v`$ exceeded $`\sqrt{2\kappa}+\epsilon`$ along a sequence, then on $`0\le s\le\sqrt T`$ it would stay above $`\sqrt{2\kappa}+\epsilon/2`$ for large $`T`$. Indeed $`\dot v\ge e/\sqrt R`$, and $`R\ge1`$ as long as $`v>0`$. This holds from a binary as well by integration from the interior. Now $`(R^{3/2})^{\displaystyle\cdot}=3v/2`$ contradicts (AV5) at $`t=1+\sqrt T`$. This completes (AV4).

To describe the desired energy $`h<0`$ set $`u=T_p(\theta)/T\in(0,1)`$ and dilate the arc by the positive spatial factor $`e(T,\theta)/h`$ with its Newtonian time scaling. Its terminal radius $`r(u,\theta)=e(T,\theta)/h`$ is positive and tends uniformly to zero at **both** ends of this parameter interval. Its radial datum $`v(u,\theta)`$ is invariant under similarity and equals the original $`D(T,\theta)`$ since the original radius was one. The two ends are now distinguished by (AV3)–(AV4). The first hit of an ordinary order has a further datum

```math
           w(u,\theta)=\sqrt{r(u,\theta)}
                  \langle \dot X,e\,c'(\theta)^t\rangle ,
                                                               \tag{AV6}
```

with $`\dot X`$ taken at the hit and in axes aligned to its position. Reflection across the line of bodies does not change any of $`r,\theta,v,w`$.

For $`u`$ on a compact subinterval of $`(0,1)`$, $`w`$ is negative uniformly close to $`\theta=0`$ and positive uniformly close to $`\theta=\ell`$. Here the **first** hit is essential. Suppose $`\theta`$ approaches an endpoint. Take any convergent subsequence of parameters to a binary target. Use the inner complex Jacobi vector $`x`$ of the limiting binary and the outer $`y`$, and a Levi-Civita chart $`x=z^2`$, $`dt/ds=|z|^2`$. With axes following $`y`$ write the square root as $`\widetilde z=e^{-i\arg(y)/2} z`$, using a continuous choice. Choose the conjugation and deck sign so the reference approach lies in the open first quadrant. The backwards tangent at the origin has **both** components strictly positive. Otherwise the collision direction is along $`y`$. Zero spin puts the exterior velocity on this same line and reflection, possibly with a deck change, fixes the regularized data. This would force the trajectory to be collinear, by regularized uniqueness.

Both components of $`\widetilde z`$ are therefore decreasing with speeds bounded away from zero near the binary, also for neighboring arcs. The first contact is on an axis when the other component is still positive. For the convergence assertion here, start in a common ordinary neighborhood a little before contact, use smooth dependence in the lift, and continue through the short neighborhood in regularized time. The two limiting components change sign, so the first axis hit varies continuously there. There can be no prior hit on the given open arc. Thus $`d|x|/dt=2\widetilde z\cdot \widetilde z_s/|\widetilde z|^2`$ tends to $`-\infty`$ while the exterior velocity stays bounded. The tangential component along the order points toward this binary, proving the two claimed signs. Compactness gives uniformity.

## A nonzero degree for one letter

Run one ejection forward from the positive hemisphere and another from the negative hemisphere, reversing the latter at its hit. The same argument works with the hemispheres interchanged. In the rotation quotient they join at the line if and only if the following four equations hold:

```math
    \Phi=\big(\theta_1-\theta_2,\ r_1-r_2,\ v_1+v_2,\ w_1+w_2\big)=0.               \tag{AV7}
```

Indeed the two tangential components of velocity are then equal after reversal. The two remaining components are the rigid rotation speed determined by angular momentum, and the normal speed determined up to sign by the energy. The sign is fixed by the prescribed crossing. To see this directly, use the orthonormal matrix basis with rows in the physical directions $`e,e^\perp`$ and Jacobi directions $`c,c'`$. At a line, spin fixes the $`e^\perp c^t`$ component and area derivative fixes the sign of the $`e^\perp(c')^t`$ component. This description works just as well when the first leg has spin $`j`$ and the reversal of the second leg also has spin $`j`$.

There are compact subintervals of the $`u`$ and $`\theta`$ intervals on whose product for the two sides $`\Phi`$ has nonzero Brouwer degree at zero. We spell out the boundary control.

* Interpolate $`r(u,\theta)`$ linearly to $`u(1-u)`$ and $`v(u,\theta)`$ to $`2u-1/2`$. For **every** interpolation parameter the equations $`r_1=r_2`$ and $`v_1+v_2=0`$ force both $`u`$'s into one common compact subinterval of $`(0,1)`$. Otherwise on a limiting sequence one radius tends to zero, hence both do. Both $`u`$'s approach endpoints. The two late signs are strictly negative, the two early ones strictly positive, and the early plus late sum is strictly positive by (AV3)–(AV4), also for the model functions. These contradictions are uniform in the angles including their endpoints. Choose a closed interval $`[a,1-a]`$ containing the admissible $`u`$'s in its interior and $`1/4`$ in its interior.
* Choose $`b>0`$ small. On the angular edges of $`[b,\ell-b]^2`$, equality of the two angles forces both to be at the same edge. There $`w_1+w_2`$ has the sign of $`\theta_1+\theta_2-\ell`$ by the binary argument, for all the retained $`u`$'s. First replace the fourth equation linearly by $`\theta_1+\theta_2-\ell=0`$. Then perform the radial interpolation of the first step, keeping the two angle equations fixed.

No boundary zero has occurred. The final system has exactly one zero at $`\theta_1=\theta_2=\ell/2`$, $`u_1=u_2=1/4`$, with nonsingular derivative. Indeed the only other way to equal the two model radii would require $`u_1+u_2=1`$, incompatible with the speed equation. Hence the degree has absolute value one. In particular there is at least one zero of (AV7). The joined motion goes from Lagrange ejection to Lagrange collapse with a single regular syzygy.

## Passing from one letter to the next

The last argument gave a compact four-dimensional box for each letter, with a strictly positive minimum of $`\|\Phi\|_\infty`$ on its boundary. These are boxes of **parameters**. No rank assumption on the map of parameters to endpoint positions is necessary.

For each of the compact families of half arcs in these boxes choose a common small ordinary radial section $`R=r_0`$ near total collision. From this section to the line in ejection time the family has lengths in a compact positive time interval, remains away from all collisions and has uniform transversality at the hits. We give details that justify uniformity at the end toward total collision. On the fixed-time families ejection times are bounded away from zero and bounded above, and actions are bounded. Thus $`R(t)\le C\sqrt t`$ uniformly from the initial end. Before a sufficiently small fixed time $`D`$ is strictly increasing from zero by $`\dot D=2h+U`$. The first crossing of a sufficiently small $`r_0`$ occurs on that leg uniformly, by compactness at the fixed time. Later portions after that time have a positive radius minimum by compactness. Each ejection hits a local unstable graph at some small positive radius. For nearby members this assertion at an early section can also be checked by the fixed-time direct graph. In detail, at a fixed ordinary fractional time near the beginning the endpoint and elapsed duration vary continuously and the endpoint is noncollinear. The graph of fixed-duration ejections near that prefix is analytic as in Theorem E. Its local inverse is obtained by transport from the analytic Lagrange chart, with no conjugate kernel for fixed duration and ordinary full-rank endpoint by the second-variation argument there. Thus nearby prefixes also belong to that chart back to zero. A finite cover, then a smaller common radius, puts **all** the section states arbitrarily close to the appropriate Lagrange rest shape, on its local graph. On the compact remaining pieces ordinary continuous dependence and the strict signs give the claimed uniform properties.

In reduced coordinates retain at $`r_0`$ the two free coordinates on this graph, called $`y`$ in (AU9), using reversed time for an arriving collapse. Fix these coordinates to their values from the two parameters of each half arc. At the join between consecutive letters we have an incoming half and an outgoing half at the **same oriented Lagrange pole**. Give the orbit momentum $`j`$. The following is the two-ended version of the Lagrange construction of Theorem AU:

> For every pair of the prescribed coordinates, the two small sections are connected by a regular passage of spin $`j`$ and energy $`h`$. Its two section states depend continuously on the prescribed coordinates and converge, uniformly over them, to the respective zero-spin graph states as $`j\to0`$. The entire passage stays in the indicated open hemisphere.

To verify this directly use $`y(0)`$ constant as the entry graph on **both** long pieces in (AU9). At each inner end the two fast coordinates are free. The integral equations (P9) with (AU4) converge on these parameter boxes with first derivatives in the fast coordinates. At zero scaled energy the middle has the rotating parabolic solution. At this solution the two limiting two-dimensional disks in the four-dimensional section meet transversely by the positivity computation (AD13). This gives a single inverse test on a small ball for all the parameters because the limiting inner maps are independent of the outer data, by the half-line argument. The solution depends continuously on those data. Its two fast parameters at the inner cuts tend to zero, while at the outer cuts we get precisely the selected graph states in the limit. We have suppressed orientation angles here by quotienting by planar rotations. No angle condition is imposed at the joins. The long pieces remain in a small pole neighborhood, the compact rescaled passage converges to constant shape, and all these statements are uniform on the fixed boxes. This proves the assertion, including absence of any syzygy in the join.

## A word of arbitrary length

Take a nonempty cyclic word of even length $`N`$. Assign alternating incoming hemispheres at the crossings and choose the parameter boxes just constructed. At every join use the preceding two-ended rule. Follow the two resulting outer states to their respective line-ups, forward on the ejection half and backward on the collapse half. These terminal data are continuous and converge uniformly to the unperturbed data for the respective parameters. They still have exactly the intended one-sided line contacts, and no collision. This follows by compactness of the remaining half arcs, separation from the line on closed interior pieces and uniform transversality near the crossing.

At each letter form (AV7) with these actual data. At $`j=0`$ this is a product map with degree of absolute value one by the product property. At $`j\ne0`$ it is a coupled map. In the **maximum norm**, its difference from the product map tends uniformly to zero independently of $`N`$. Each individual equation only uses the two adjacent joins, from a finite list of families. On the boundary of the whole product box at least one coordinate box is on its boundary. That letter alone supplies a uniform positive lower bound for the maximum norm of the unperturbed map. Choose $`j_0`$ so the perturbation is smaller than this bound for every pair of families. Linear interpolation has no boundary zero. Homotopy invariance of degree gives a simultaneous solution for every such word.

At the zeros the regular matching in (AV7) makes this a single orbit. Uniqueness of ordinary dynamics gives periodicity in reduced phase space. In physical space the rotations made to align the joins compose to one return rotation. The uniform radial, gap and time bounds follow from the compact half arcs, the two outer log passages with $`|v|`$ bounded below, and the central limit (AU1). In particular the time below $`r_0`$ at a join is bounded by $`C r_0^{3/2}`$, and the two outer halves give a positive lower bound on the time between syzygies.

Finally exhaust a prescribed bi-infinite word by longer central strings completed to even periods. At fixed nonzero $`j`$ use the compact crossing states, or take a diagonal subsequence of the parameters of every fixed letter. Each matching equation involves only finitely many neighbors, so all equations continue to hold. The positive lower time bound gives a complete two-sided trajectory. This proves Theorem AV. $`\square`$

For a reduced free homotopy class take its reduced cyclic word and select the starting hemisphere as in the [word correspondence of Moeckel and Montgomery](https://arxiv.org/pdf/1412.2263#page=2). In the full-alphabet range this gives the class with the prescribed crossings exactly, without cancellations. For a word with repetitions the same proof preserves the repetitions. No assertion of uniqueness or dynamical stability is involved.

## Prescribing the starting positions as well

There is a further use of the first-hit construction. Let $`q`$ be **any** ordinary noncollinear starting triangle, with arbitrary positive masses. Write $`E_q(T)`$ for the energy of its direct collapse of duration $`T`$, and $`E_{\min}(q)`$ for the minimum of this function.

**Fixed-placement consequence.** Suppose $`E_{\min}(q)<h<0`$. For all sufficiently small prescribed nonzero momenta, every prescribed one-sided sequence on $`\mathcal A`$ occurs from this same $`q`$ at energy $`h`$, with at least two distinct choices of velocity at fixed center velocity. The whole future in the centered frame is bounded and collision-free. In particular the assertion holds if

```math
                    0<-h R(q)<\kappa
```

or at the right endpoint if the triangle is not equilateral. With equal or sufficiently close masses all three labels are available. The small-momentum threshold may depend on the triangle and energy, but is independent of the sequence.

To see the energy range, put $`H=-h`$ and use the rectilinear equilateral ejection and return at energy $`h`$, of period $`P=\pi\kappa/(\sqrt2 H^{3/2})`$. Its maximum radius is $`\kappa/H`$. The radial comparison (NC3) shows that $`E_q(P/2)<h`$ under the stated size test. At equality of the sizes a higher energy would make the comparison strict, and equality of energy would require the equilateral motion. The minimum is attained since the limits at short and long times are $`+\infty`$ and zero, and the curve is negative at long times.

Take disjoint compact duration intervals on either side of a minimum, with $`E_q-h`$ of opposite signs at the endpoints of each and $`E_q`$ strictly negative throughout each interval. Such intervals exist by continuity and uniqueness of the parabolic duration. Use oriented shape coordinates $`z`$ centered at $`q`$, and $`q(z)`$ a local choice of representative of the same mass radius $`R(q)`$. The strict tests persist on a small closed coordinate disk. On each duration interval form the direct ejections to $`q(z)`$ in time $`T`$ and dilate their positions by $`E_{q(z)}(T)/h`$, with the corresponding time scaling. These have the prescribed energy. The residual for the **starting** position, before reversing the ejection, in the rotation quotient is

```math
              \left(z,\ R(q)(E_{q(z)}(T)/h-1)\right).             \tag{AV8}
```

It has degree of absolute value one on each disk times interval, since on $`z=0`$ its last component changes sign. No derivative test on the duration roots is required.

Regard this family run backward as the prefix of the desired word. As for the ordinary half arcs, cut it at a small uniform radius in its Lagrange chart. Use the two-ended rule to connect this prefix to the first outgoing half. At the external end of the prefix, integrate back from the chosen section for the **same elapsed time** as on that part of the unperturbed family. The resulting position residual converges uniformly to (AV8). There are no syzygies on that prefix because of compactness and its fixed hemisphere. The orientation now fixes which sign to use before the first letter. For a finite initial string use the ordinary boxes at all its letters, completing the last join by a fixed outgoing graph datum. The maximum-norm degree argument applies to the product with (AV8) in place of a missing prior letter. Take a diagonal subsequence for the infinite string. At each zero a single rotation and the prescribed translation align the triangle to $`q`$.

At zero spin the velocities from the two compact sets of duration roots are disjoint by uniqueness of an ordinary initial value problem until total collision. By compactness they remain separated for small momentum, uniformly in all completions. This proves the assertion. More generally any finite number of disjoint duration intervals with strict sign changes gives that many families. This argument concerns the existence of velocities. The quantitative construction of AW supplies a computable choice on explicit boxes.
