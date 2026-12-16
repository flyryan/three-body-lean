# A sharp free-time criterion for Euler ejections

[Project](../README.md) · [Source map and verification](Verification.md) · [References](References.md)

## The question in pictures

Take a snapshot of three masses moving apart along a line. Rewind until their mutual distances vanish. The path under discussion keeps all three separations in a fixed ratio throughout. Gravity allows such a motion when the gaps have the right proportions for the masses.

One might try to improve on it by moving the middle body off the line for part of the trip. This can keep the masses farther apart, but it costs extra motion. Action measures the integrated cost of both effects. We ask whether the original path wins against *every* route between those two snapshots, even if the other route takes a different amount of time.

For a middle mass $`m`$ between two unit masses, $`m=55/4`$ is the dividing line. At equality the straight path still wins in the sense of attaining the minimum. For unequal outer masses the same test uses two force coefficients. Finding those coefficients requires the Euler shape for the chosen ordering.

## Precise statement

Work in relative coordinates for three positive masses and $`G>0`$. Removing the center of mass leaves two vector coordinates, each in $`\mathbb R^d`$, with $`d\ge 2`$. Let $`X_*`$ be a collinear central configuration of unit mass norm. In orthonormal coordinates aligned with it, a configuration is $`(x,y)`$, with $`X_*=(e,0)`$ for a unit vector $`e`$. Write

```math
\begin{gathered}
V(x,y)=\sum_i\frac{c_i}{\lVert x+z_i y\rVert},\\[5pt]
U=\sum_i c_i,\qquad L=\sum_i c_i z_i^2,\qquad \sum_i c_i z_i=0.
\end{gathered}
```

Here $`i`$ runs over the three pairs, $`c_i>0`$ and $`V`$ is the positive Newtonian force function. The last equation is the Euler balance condition. The force matrix in these coordinates is diagonal with entries $`U,L`$. Explicit formulas follow below.

Let $`h\ge0`$. Define the expanding ray by $`x(t)=r(t)e`$, $`y(t)=0`$,

```math
r(0)=0,\qquad \dot r(t)=\sqrt{2h+2U/r(t)}\quad(t>0).
```

Choose any $`T>0`$. Among all absolutely continuous paths from $`(0,0)`$ to $`(r(T)e,0)`$ with **arbitrary positive duration** $`S`$, the Euler ray minimizes

```math
\mathcal A_h=\int_0^S\left(\frac{\lVert\dot x\rVert^2+\lVert\dot y\rVert^2}{2}+V(x,y)+h\right)\,dt
```

**if and only if $`8L\le 9U`$.** This includes equality. When the inequality is reversed strictly, there is a path of the very same duration $`T`$ with strictly smaller action.

Competitors have finite action and nonzero pair separations almost everywhere. Isolated collisions are allowed. We require no symmetry, fixed energy, planarity within a larger space, or equations of motion for competitors. Candidates of infinite action cannot improve on the finite ray. For necessity one needs a unit vector perpendicular to $`e`$ in physical space. The lower bound alone works without that requirement.

The checked physical statements are [`Gaps.all_energies`](../ThreeBody/Clock.lean) and [`Gaps.parabolic_criterion`](../ThreeBody/Physical.lean). [`Outer.sharp`](../ThreeBody/Symmetric.lean) specializes the physical masses. The normalized comparison [`Euler.minimizes_iff`](../ThreeBody/Necessity.lean) allows any nonempty finite index set of pairs of the displayed form.

## Why the straight path wins

The proof assigns a number to each configuration. If the change in this number during any trip is at most the trip's action, then two snapshots alone give a lower bound on all trips between them. The Euler path attains that bound.

Put $`A=\lVert x\rVert^2`$, $`B=\lVert y\rVert^2`$. For $`\epsilon>0`$ set

```math
\rho=\sqrt{A+\tfrac34 B+\epsilon},\qquad P=A+\tfrac9{16} B.
```

For every positive distance $`d`$,

```math
\frac1d-\frac3{2\rho}+\frac{d^2}{2\rho^3}
=\frac{(d-\rho)^2(d+2\rho)}{2d\rho^3}\ge0.
```

Apply this identity to $`d_i=\lVert x+z_i y\rVert`$ with weights $`c_i`$. The mixed term cancels by balance. When $`8L\le9U`$,

```math
V\ \ge\ \frac{3U}{2\rho}-\frac{UA+LB}{2\rho^3}
\ \ge\ \frac{UP}{\rho^3}.
```

The choice $`3/4`$ can be found by using a general coefficient $`\alpha`$ in place of $`3/4`$. Demand that $`P=A+\alpha^2 B`$. The allowed ratio becomes $`L/U\le3\alpha-2\alpha^2`$, whose maximum is $`9/8`$ at $`\alpha=3/4`$.

Define the position-dependent function

```math
S_\epsilon(x,y)=\int_0^{\sqrt{\rho}} 2\sqrt{2h z^2+2U}\,dz.
```

Its gradient is $`\sqrt{2h\rho+2U}\,(x,\tfrac34 y)/\rho^{3/2}`$. Since $`P\le\rho^2`$,

```math
\frac12\lVert\nabla S_\epsilon\rVert^2
=\left(\frac h{\rho^2}+\frac U{\rho^3}\right)P\le h+V.
```

Completing a square gives $`\frac d{dt}S_\epsilon\le K+V+h`$ almost everywhere. The smoothing keeps the composition absolutely continuous on the whole time interval. Integrate first, then take $`\epsilon\downarrow0`$ only at the two endpoints. This argument does not evaluate a velocity at collision.

On the ray, $`\frac d{dt}S_0=\dot r^2=K+V+h`$ for $`t>0`$. The endpoint value at zero is finite and continuous. The nonnegative derivative form of the fundamental theorem of calculus gives integrability and equality up to collision. Thus every finite competitor pays at least the ray's action, with its own duration allowed.

The essential steps are in [Model](../ThreeBody/Model.lean), [Action](../ThreeBody/Action.lean) and [Orbit](../ThreeBody/Orbit.lean).

## How to beat it on the other side

Suppose $`8L>9U`$. Pick $`k>0`$ so that $`\mu=1/4+k^2<2L/(9U)`$. Applying the mean value theorem to $`r\sqrt r`$ on $`[0,t]`$ gives

```math
r(t)^3=\tfrac92\big(U+h\,r(c)\big)t^2\qquad(0 < c < t).
```

Consequently $`L/r(t)^3>\mu/t^2`$ for all sufficiently small positive $`t`$. Choose $`0<b<T`$ in this range and $`a=b\exp(-\pi/k)`$. Define

```math
f(t)=\sqrt t\,\sin\big(k\log(t/a)\big)\quad(a\le t\le b)
```

and extend by zero. It is absolutely continuous and strictly positive in the interior. The derivatives may jump at $`a,b`$. On the open test interval, $`f''=-\mu f/t^2`$, so integrating $`(ff')'`$ gives $`\int_a^b f'^2=\int_a^b \mu f^2/t^2`$.

Keep $`x=r e`$, and put $`y=\delta f n`$ with $`n`$ a perpendicular unit vector. For transverse displacement $`u`$, write

```math
D_i=\sqrt{r^2+z_i^2u^2},\qquad Q(r,u)=
\sum_i \frac{2c_i z_i^2}{rD_i(r+D_i)}.
```

Rationalizing the difference gives the **exact** potential change $`-u^2 Q(r,u)/2`$. At zero displacement, $`Q(r,0)=L/r^3`$. Compactness of $`[a,b]`$ and continuity give one $`\delta>0`$ such that $`Q(r(t),\delta f(t))>\mu/t^2`$ throughout this interval. The action change is therefore

```math
\frac{\delta^2}{2}\int_a^b\big(f'^2-Q(r,\delta f) f^2\big)\,dt < 0.
```

This is an actual cheaper path. The compactness step guarantees a suitable amplitude without estimating how large it can be.

See [Hardy](../ThreeBody/Hardy.lean), [Window](../ThreeBody/Window.lean), [Loss](../ThreeBody/Loss.lean) and [Necessity](../ThreeBody/Necessity.lean).

## Computing the coefficients from masses

Choose labels in order along the reference line. Put $`M=m_1+m_2+m_3`$ and

```math
\begin{gathered}
p=m_1m_2/M,\qquad q=m_2m_3/M,\\[5pt]
s=m_1m_3/M,\qquad C=GM.
\end{gathered}
```

For adjacent displacement vectors $`u=q_2-q_1`$ and $`w=q_3-q_2`$, the relative squared mass norm is $`p|u|^2+q|w|^2+s|u+w|^2`$. The corresponding force function is $`C(p/|u|+q/|w|+s/|u+w|)`$.

Choose positive reference gaps $`a,b`$ satisfying

```math
\begin{gathered}
pa^2+qb^2+s(a+b)^2=1,\\[5pt]
A_0\left(\frac q{b^2}+\frac{s}{(a+b)^2}\right)=
B_0\left(\frac p{a^2}+\frac{s}{(a+b)^2}\right),
\end{gathered}
```

where $`A_0=pa+s(a+b)`$ and $`B_0=qb+s(a+b)`$. An interior root of [`balancePoly`](../ThreeBody/Masses.lean) followed by normalization supplies such gaps for every positive mass triple. Write $`D=\sqrt{pq+s(p+q)}`$, $`\ell=-B_0/D`$, $`j=A_0/D`$. The invertible change of variables

```math
u=ax+\ell y,\qquad w=bx+jy
```

makes the relative squared mass norm exactly $`|x|^2+|y|^2`$. In the same order as the pairs $`(12,23,13)`$,

```math
\begin{gathered}
(c_1,c_2,c_3)=C\left(\frac p a,\frac q b,\frac s{a+b}\right),\\[5pt]
(z_1,z_2,z_3)=\left(\frac{\ell}a,\frac j b,\frac{\ell+j}{a+b}\right).
\end{gathered}
```

The [coordinate proof](../ThreeBody/Coordinates.lean) and the [path transformation](../ThreeBody/Physical.lean) check both directions. [Newton](../ThreeBody/Newton.lean) derives the two gap acceleration equations. [Clock](../ThreeBody/Clock.lean) constructs the ray by inverting the strictly increasing time integral

```math
t(s)=\int_0^s\frac{2z^2}{\sqrt{2hz^2+2U}}\,dz,\qquad s=\sqrt{r}.
```

At zero energy one can use $`r(t)=(9U/2)^{1/3}t^{2/3}`$ directly.

For $`(m_1,m_2,m_3)=(1,m,1)`$ the normalized gaps are $`a=b=1/\sqrt 2`$. The two coefficients are

```math
U=2\sqrt2\,G(m+1/4),\qquad L=2\sqrt2\,G(m+2).
```

Thus $`8L\le9U`$ is equivalent to $`m\ge55/4`$. For three unit masses $`L/U=12/5`$, on the strictly unstable side for the action. The ratio $`55/4`$ appears in [Moeckel's earlier isosceles result](References.md). Questions about priority for broader statements are welcome.
