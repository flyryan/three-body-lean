# Exactly two launches lead to a collision

[Classification](../ThreeBody/SpatialShearPoles.lean#L85) · [All the bounds](../ThreeBody/SpatialShearFate.lean#L37) · [What a program can decide](FixedData.md) · [Lean audit](AuditVelocitySphere.md)

Put two equal masses one unit apart. Place a third equal mass far away on the same line, moving away from them. Now redistribute the three starting velocities while keeping the energy, linear momentum, angular momentum and initial rate of expansion fixed.

**For the starting positions and range of speeds below, the allowed velocities form a sphere. Exactly two points on it lead to a collision.** At either point the close pair collides again and again. Everywhere else all three bodies miss each other forever. The third body escapes in every case.

How close is a miss? In one example the pair starts one unit apart and passes within a quarter of a millionth of a unit on every close approach. We can predict a narrow range for every one of those distances before tracing the motion.

## What stays fixed

Take the three masses and the gravitational constant to be one. Write $`X=(1,0,0)`$. Choose any real $`1\le p\le 2`$ and begin with this [reference launch](../ThreeBody/SpatialShearPositions.lean#L34).

| Body | Position | Velocity |
| --- | --- | --- |
| A | $`1026X`$ | $`pX`$ |
| B | $`-X/2`$ | 0 |
| C | $`X/2`$ | 0 |

Keep the positions fixed. Allow velocities in all three dimensions. Require the same [linear and angular momenta and energy](../ThreeBody/SpatialKickMirror.lean#L24) and the same [initial rate of change](../ThreeBody/SpatialShearShell.lean#L42) of the moment of inertia $`I`$ about the center of mass. In these units,

```math
P=pX,\qquad L=0,\qquad I'(0)/2=684p,
```

```math
E_{\rm cm}=\frac{p^2}{3}-1-\frac{2}{2053}-\frac{2}{2051}.
```

The energy is measured in the center of mass frame. The range includes negative, zero and positive energies. The expansion rate is fixed only at launch.

## Which velocities work?

Write $`x=V_C-V_B`$ and $`w=2736p/1403569`$. [Lean proves both directions](../ThreeBody/SpatialShearSphere.lean#L77). The constraints hold exactly when

```math
\left\|x-\tfrac{w}{2}X\right\|=\tfrac{w}{2}
```

and the [three velocities](../ThreeBody/SpatialShearShell.lean#L52) are

```math
\begin{gathered}V_A=pX-\tfrac{x}{2052},\\ V_B=-\tfrac{2051}{4104}x,\qquad V_C=\tfrac{2053}{4104}x.\end{gathered}
```

The momentum and expansion constraints force this formula once we know $`x`$. Equal energy then says $`\|x\|^2=w\,X\cdot x`$. Completing the square gives the sphere. Its two poles $`x=0`$ and $`x=wX`$ give [distinct permitted launches](../ThreeBody/SpatialShearPoles.lean#L55).

## What happens at every later time?

Let $`u=\|X\times x\|`$ be the speed of the pair across the original line, measured relative to each other. Write $`r(t)`$ for the distance between B and C. Use the [specified continuation at a binary collision](Spatial.md). In every case the motion lasts forever into the future, A escapes and B and C stay within a bounded distance of one another.

* **At either pole**, $`u=0`$. For every $`T\ge 0`$ the pair collides somewhere in the open interval $`(T,T+13)`$.
* **Everywhere else**, $`u>0`$. A stays at least 1,024 units from both B and C. At every future time $`0.24995u^2<r(t)<2`$. Every open interval $`(T,T+15)`$ with $`T\ge 0`$ contains a local minimum. [Every local minimum](../ThreeBody/SpatialShearPericenter.lean#L45) at nonnegative time satisfies

```math
0.24995u^2 < r(t)<0.25006u^2.
```

For example, take $`p=1`$, $`Y=(0,1,0)`$ and $`x=w(X+Y)/2`$. Then $`u=1368/1403569`$. The band above puts every closest approach between $`2.374\times10^{-7}`$ and $`2.376\times10^{-7}`$. These are rounded bounds from the formula.

## Why the small sideways speed survives

A pulls on both members of the pair. The difference between those pulls can turn the pair, so a small initial sideways motion might conceivably vanish much later. The key [estimate on the total change](../ThreeBody/SpatialShearAvoidance.lean#L50) scales with the sideways speed itself. For the relative angular momentum per unit reduced mass $`J=(C-B)\times(\dot C-\dot B)`$ it gives

```math
\|J(t)-J(0)\|\le u/10000,\qquad \|J(0)\|=u.
```

So even the smallest positive $`u`$ keeps a positive margin forever. The proof controls the changing direction of the line to A as well as the torque on the pair. It gives a [sufficient test for other masses](../ThreeBody/SpatialShearGlobal.lean#L58) when the escape, size and torque bounds in that theorem hold. The complete sphere classification uses the specific data above.

The [repeated collision test](Recurrence.md) by itself leaves open whether one isolated collision occurs. Here we rule out even one away from the poles. [Collision-free launches](../ThreeBody/SpatialShearModulus.lean#L50) can be arbitrarily close to the reference launch with every listed constraint unchanged.

## Check in Lean

After the [library build](Verification.md), save this as `Check.lean` and run `lake env lean Check.lean`.

```lean
import ThreeBody.SpatialShearExplicit
open ThreeBody.Space.Tidal
open Shear.Example
#check level_iff
#check registered
#check distinct
#print Fate
#check classify
#print axioms classify
```

Check the definition of `Level`, the order of the bodies, and the distinction between a bound for every time and the tighter bound at a local minimum. The [program example](FixedData.md) uses a single circle on this sphere.
