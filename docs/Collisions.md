# Which launches produce a collision?

[Main theorem](../ThreeBody/SpatialTuneResults.lean#L46) · [A rational example](../ThreeBody/SpatialTuneExample.lean#L57) · [Physical statement](../ThreeBody/SpatialTuneCatalog.lean#L29) · [Proof index](AuditContacts.md)

**Pick a pass, even the millionth.** In this family there is exactly one sideways velocity that makes the pair collide on that pass. They miss each other on every other pass.

Imagine turning the velocity down a little at a time. The first setting that produces a collision gives contact on the first pass. The next gives contact on the second pass, and so on. These settings get closer and closer together. **At their limit the bodies never collide.** Their passes get arbitrarily close. [Their spacing](Spacing.md) tells us why an error in one direction is more dangerous than the same error in the other direction.

This is a classification for one family of launches. The proofs give an exact test in terms of real numbers. Deciding whether a measured velocity equals one of those numbers is a separate problem. [The inverse question](Aiming.md) asks which velocities produce a chosen gap. [The calculation for final rotation](Spin.md) applies even to velocities that produce a collision.

The [probability of an actual close pass](Chance.md) uses a uniform draw of the sideways velocity. Every exact collision setting can be removed without changing that probability.

## An example with exact starting data

Start three unit point masses in a plane with gravitational constant one. All distances below use the starting distance between B and C as the unit.

| Body | Starting position | Starting velocity |
| --- | --- | --- |
| A | $`(300,400)`$ | $`p(3/5,4/5)`$ |
| B | $`(-1/2,0)`$ | $`(0,-k/2)`$ |
| C | $`(1/2,0)`$ | $`(0,k/2)`$ |

Set $`p=1`$ and $`k=-0.000001805`$ exactly. Lean checks [three facts about this launch](../ThreeBody/SpatialTuneExample.lean#L28).

* B and C always stay **more than $`2\times10^{-19}`$** apart.
* They pass **within $`10^{-18}`$** of each other infinitely often.
* A escapes and stays at least 498 units away from both of them. All three obey Newton's equations for every future time.

All these conclusions hold for every $`k`$ in [the interval from −0.0000018051 through −0.0000018050](../ThreeBody/SpatialTuneExample.lean#L51). The total energy in the center-of-mass frame is below $`-2/3`$. The proof bounds the distances from the initial data. It does not require a numerical simulation to resolve such a small gap. The model treats the bodies as points. Physical bodies with finite size could touch long before a pass this close.

## The collision sequence

Hold $`p\ge 1`$ fixed. Let $`k`$ vary from −0.01 through 0.01. Count every local minimum of the B–C distance after release, starting at $`n=0`$. At a collision we follow the project's [regularized continuation](Spatial.md), which keeps the labels of the bodies.

[Lean constructs a strictly decreasing sequence](../ThreeBody/SpatialTuneOrder.lean#L47) of sideways velocities

```math
0>k_0>k_1>k_2>\cdots\longrightarrow k_{\ast}.
```

| Choice of $`k`$ | What happens to B and C |
| --- | --- |
| $`k=k_n`$ | [One collision](../ThreeBody/SpatialTuneDecision.lean#L48), on pass $`n`$. The pair stays a positive distance apart at all sufficiently late times. |
| $`k=k_{\ast}`$ | [No collision](NearMisses.md). Late closest distances shrink like $`D/t^4`$ with $`D>0`$. |
| Every other value in the interval | [A positive minimum clearance](../ThreeBody/SpatialTuneClosest.lean#L68) for the entire future. |

A escapes in every case. [The same classification holds at fixed energy](../ThreeBody/SpatialTuneResults.lean#L55) for any $`e\ge -2/3`$, when [the outer speed](../ThreeBody/SpaceFlyoutShootEnergy.lean#L39) varies with $`k`$. More generally it holds for any speed rule $`p=\varphi(k)\ge 1`$ whose change is at most three times the change in $`k`$ in absolute value.

Pick a future time and a positive tolerance on the launch velocity. Within that tolerance of $`k_{\ast}`$ there is a launch whose [only collision comes after that time](../ThreeBody/SpatialTuneHorizon.lean#L57). If we can instead certify that $`k>k_{\ast}`$, there is a [deadline for a possible collision](../ThreeBody/SpatialTuneHorizon.lean#L30). Any such collision time $`t`$ must satisfy

```math
(k-k_{\ast})\,p\,\bigl(498+0.9\,p\,t\bigr)^2\le 4.5.
```

If the inequality already fails at release, there will be no collision. The classification also rules out collisions for $`k\le k_{\ast}`$ and for $`k\ge 0`$.

## How close can they ever get?

[Which pass comes closest?](Closest.md) At some velocities there is a tie between consecutive passes. At others there is no closest instant, even with a positive lower bound.

Let $`d`$ be the distance **in sideways velocity** from $`k`$ to the nearest member of $`\{k_{\ast},k_0,k_1,\ldots\}`$. Between consecutive collision velocities it is enough to [check the two neighbors](../ThreeBody/SpatialTuneBracket.lean#L49). Write $`r(t)`$ for the **physical distance** between B and C.

[The two-sided bound](../ThreeBody/SpatialTuneClosest.lean#L56) is

```math
0.246\,d^2\ \le\ \inf_{t\ge0} r(t)\ \le\ 0.254\,d^2.
```

The infimum is the greatest lower bound on all future separations. The bodies need never reach it. At $`k_{\ast}`$ the infimum is zero even though the distance at every finite time is positive.

As the launch approaches the limiting velocity, [the bounds narrow to an exact quadratic law](Sensitivity.md). There are two further estimates.

* For the [distance at a specified pass](../ThreeBody/SpatialTuneClosest.lean#L27), use the same bounds with $`d=|k-k_n|`$.
* For the [limit of the successive closest distances](../ThreeBody/SpatialTuneCatalog.lean#L45), use $`d=|k-k_{\ast}|`$ and replace 0.246 and 0.254 by 0.2468 and 0.2532. This explains how one collision can occur even when the late passes have a positive lower bound.

For the rational example we only need the [checked interval](../ThreeBody/SpaceFlyoutKickBounds.lean#L66) for $`k_{\ast}`$. The entire example interval lies below it. The nearest member is therefore $`k_{\ast}`$ itself, and [simple inequalities](../ThreeBody/SpatialTuneNarrow.lean#L39) put $`d`$ between $`9.9\times10^{-10}`$ and $`1.9\times10^{-9}`$.

## How fast do the collision velocities converge?

[We can enclose the limiting velocity directly from the initial positions and a speed or energy](Wave.md). Even a very narrow interval with that velocity in its interior contains infinitely many collision velocities.

Let $`t_n`$ be the time of pass $`n`$ **on the limiting launch**, with $`p_{\ast}=\varphi(k_{\ast})`$. [Lean proves](../ThreeBody/SpatialTuneWindow.lean#L27) that for all sufficiently large $`n`$,

```math
0.39\ \le\ p_{\ast}^3\,t_n^2\,(k_n-k_{\ast})\ \le\ 0.50.
```

The times grow in proportion to the pass number. The velocity differences therefore shrink at the [inverse-square rate](../ThreeBody/SpatialTuneWindow.lean#L51).

There is an exact limit if we label each launch by its **final signed angular momentum** $`F(k)`$ for the inner pair, per unit of reduced mass. Let $`P`$ be the limiting orbital period on the tuned launch and let $`D`$ be the limit of $`t_n^4 r(t_n)`$ on that launch. Then [the coefficient is](../ThreeBody/SpatialTuneCoefficient.lean#L29)

```math
\lim_{n\to\infty}(n+1)^2 F(k_n)=\frac{2\sqrt D}{P^2}.
```

The expression on the left uses the final angular momentum of the launch that collides on pass $`n`$. For fixed speed or fixed energy the [derivative at the limiting velocity](Sensitivity.md#one-multiplier-for-all-three) gives the exact limit in the original velocity as well.

```math
\lim_{n\to\infty}(n+1)^2(k_n-k_{\ast})
   = \frac{2\sqrt D}{P^2 F'(k_{\ast})}.
```

[The proof](../ThreeBody/SpatialSmoothAccumulation.lean#L54) also covers continuously differentiable speed rules satisfying the stated bounds.

## Why the proof works

1. **Count every pass.** An ordinary time step can skip the deepest part of an encounter. The proof [changes the clock](../ThreeBody/SpatialTuneSpin.lean#L53) and tracks the radius and its rate of change around each orbit. It then [checks in physical time](../ThreeBody/SpatialTunePasses.lean#L48) that every positive-time local minimum appears exactly once. Pass $`n`$ occurs between $`(n+1)/4`$ and $`6(n+1)`$.
2. **Vary the launch.** Let $`J_n(k)`$ be the signed angular momentum at that pass. [It vanishes exactly at contact](../ThreeBody/SpatialTuneReading.lean#L34). The hard part is comparing two motions whose closest passes occur at slightly different times. After [accounting for the shift](../ThreeBody/SpatialTuneTransfer.lean#L42), the [slope between any two launches](../ThreeBody/SpatialTuneZero.lean#L32) lies between $`127/128`$ and $`129/128`$, independently of the pass number. Opposite signs at the ends of the interval give [one unique zero](../ThreeBody/SpatialTuneLaunch.lean#L46).
3. **Rule out a second contact.** An estimate on [how much the torque can oppose the spin](../ThreeBody/SpatialTuneSign.lean#L75) covers even the instant of contact. [Once the signed spin reaches zero it is strictly positive at all later times](../ThreeBody/SpatialTuneCrossing.lean#L31). Combined with the positive slope this orders the collision velocities.
4. **Pass to infinity.** The [error bound for differences of spins](../ThreeBody/SpatialTuneSecant.lean#L44) improves with each pass. After subtracting the final spins, the remaining difference is at most $`4|k-l|/(480+0.45(n+1))`$ for launches $`k,l`$. Multiplying by $`t_n^2`$ and using [the tuned orbit's spin law](../ThreeBody/SpatialTuneScale.lean#L52) gives the coefficient above.
5. **Control the time between passes.** The [exact relation at a minimum](../ThreeBody/SpatialTuneFormula.lean#L29) between distance, energy and angular momentum makes the distance approximately one quarter of the squared spin. [Minimizing over a compact time interval](../ThreeBody/SpatialTuneGlobal.lean#L51) converts the bounds on individual passes into a guarantee for every instant.

## Earlier work and scope

In the wider class of escapes with a bounded pair, [a symmetry test](Recurrence.md) decides whether there are infinitely many collisions. The count and location of individual collision velocities studied here require additional information.

Jacques Lévy studied [binary collisions](https://www.numdam.org/item/THESE_1943__252__1_0.pdf#page=33) and [infinitely many close passes](https://www.numdam.org/item/THESE_1943__252__1_0.pdf#page=37) in his 1943 thesis. In chapter II he worked at positive total energy. In sections 15 and 16 he discussed the exception where every minimum is a collision and varied initial data to obtain zero limiting spin. [Section 19](https://www.numdam.org/item/THESE_1943__252__1_0.pdf#page=52) describes how the limiting sense of rotation changes across the set of close approaches.

The comparison worth checking is whether earlier work gives **a unique collision velocity for every pass in a specified family**, the **inverse-square approach to a collision-free limit** and the **two-sided distance estimate for the whole future**. Priority is open. These proofs use one planar geometry with equal masses. A complete classification for arbitrary inputs remains open. The [limits of exact decisions from approximations](Names.md) are a separate issue.

## Reproduction

Follow [the setup instructions](Verification.md), then run these commands at the repository root.

```sh
lake build ThreeBody.SpatialTuneResults
lake env leanchecker --fresh ThreeBody.SpatialTuneResults
```

To inspect the theorem statements and their axioms, run

```sh
lake env lean --stdin <<'LEAN'
import ThreeBody.SpatialTuneResults
open ThreeBody.Space.Tidal.Shooting.Slow
#print Curve.Diagram
#print Curve.Catalog
#print CloseExample.Misses
#print axioms Curve.fixed_speed
#print axioms Curve.fixed_energy
#print axioms Curve.all_time
#print axioms Curve.horizon
#print axioms CloseExample.rational
LEAN
```

The [audit](AuditContacts.md) lists the supporting declarations. These commands check mathematical proofs. They do not compute a decimal value for a requested $`k_n`$.
