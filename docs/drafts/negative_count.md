# An interval with exactly two direct launches

[Subject index](README.md#negative-energy-and-collapse-times) · [Reader’s guide](../NegativeEnergy.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** Lean checks [the count and the time bounds](../TwoLaunches.md) using a finite comparison for the late arrival. The results about derivatives, prediction algorithms and excluding earlier lineups in specific examples need separate review. [Reproduce the calculations](../../checks/README.md#negative-energy).

<details>
<summary>Definitions and results used below</summary>

* [G · Motion between two prescribed shapes and sizes](gram_arcs.md)
* [S1–S4 · Excluding an earlier lineup](shape_barrier.md)

</details>

Fix an ordinary noncollinear triangle of arbitrary positive masses, let $`R=\sqrt{I}`$ at that triangle and let $`\kappa`$ be the minimum of $`U\sqrt I`$, attained at equilateral shapes. All energies here are centered. A **direct** collapse has no line-up between the given instant and total collision. The shape is free to change throughout.

Let $`\theta_*`$ be the positive solution in $`(0,\pi)`$ of $`3\sin\theta_*=\theta_*`$ and put

```math
       x_*=(1-\cos\theta_*)/2 .
```

In particular $`x_*>0.82`$.

**Theorem (two direct launches).** For every negative energy $`-H`$ satisfying

```math
                   0< H R/\kappa\le x_*                            \tag{NC1}
```

there are **exactly two** direct collapse velocities, at distinct durations. Both are simple solutions of the scalar energy equation. With

```math
         P=\frac{\pi\kappa}{\sqrt2 H^{3/2}}
```

one duration lies in $`(0,P/4)`$ and one in $`(3P/4,\infty)`$. At the short duration the energy of the fixed-time launch decreases strictly with duration, and at the long one it increases strictly. Both velocities and durations depend real analytically on the data near each such match. The time and velocity pairs can be computed without any symmetry condition. No inference excluding launches with earlier line-ups follows from this count.

In fact, for $`0<HR/\kappa<1`$ there are always at least two direct solutions. For this larger interval, write $`HR/\kappa=(1-\cos\theta)/2`$ with $`0<\theta<\pi`$. All total-collision times at this energy, including those with earlier line-ups, lie outside

```math
               (\tau_\theta P,(1-\tau_\theta)P),\qquad
               \tau_\theta=(\theta-\sin\theta)/(2\pi).             \tag{NC2}
```

For $`T\ge3P/4`$ there is at most one direct solution even in this larger interval.

## A radial comparison for all ejections

Reverse time from collision. For $`0<t<P`$ take the equilateral mass radius $`r`$ at energy $`-H`$, expanding from zero and then returning to zero. It solves $`r''=-\kappa/r^2`$. Use the parameterization

```math
     r=\frac{\kappa}{2H}(1-\cos u),\qquad
     t=\frac{\kappa}{(2H)^{3/2}}(u-\sin u).
```

For the squared mass radius $`I(t)`$ of any ejection of the same energy we have

```math
 \left[r^2\left(\frac{I-r^2}{r}\right)'\right]'
  =r\left[2\left(U-\frac{\kappa}{r}\right)
             +\frac{\kappa}{r^3}(I-r^2)\right]\ \ge 0 .            \tag{NC3}
```

This uses $`I''=-4H+2U`$ and the tangent bound on $`\kappa/\sqrt I`$ as a function of $`I`$. The bracket being differentiated tends to zero at total collision, as does $`(I-r^2)/r`$, by the collision estimates $`I=O(t^{4/3})`$, $`I'=O(t^{1/3})`$. At any intervening binary $`I'`$ is continuous and the singularity of $`U`$ is integrable. Thus $`I\ge r^2`$ up to the earlier of the given end and $`P`$. While $`r'\ge0`$ one has also

```math
             \tfrac12 I'\ge r'(I+r^2)/(2r)\ge r'r.                 \tag{NC4}
```

The radius comparison gives (NC2). Equality at an endpoint of the forbidden interval requires the equilateral motion throughout the intervening arc, by equality in (NC3). These conclusions do not require the no-line-up hypothesis.

Let $`E(T)`$ be the energy of the unique direct motion of duration $`T`$ to the given triangle in this ejection convention. It is real analytic, tends to $`+\infty`$ at zero and tends to zero at infinity by the fixed-time theory. At $`T=P/2`$ it is strictly less than $`-H`$ for $`HR/\kappa<1`$. Indeed, otherwise compare this ejection with the radius at $`-H`$ by (NC3), adding $`4r(E(T)+H)\ge0`$ to its right side. At $`P/2`$ the reference radius $`\kappa/H`$ exceeds the prescribed $`R`$. This is impossible. Continuity proves at least one match on each side of the excluded interval.

## Slope of the energy equation

Reduce a particular direct solution of duration $`T`$ to unit duration by dividing time by $`T`$ and positions by $`T^{2/3}`$. Use

```math
   z=T^{-4/3},\quad j=z R^2,\quad e=T^{2/3}E(T),\quad
   w(z)=W_1(zH_{\rm end}),\quad D=\tfrac12 I'(1),\quad Q=z^2 w''(z)
```

in the scaled motion, with $`H_{\rm end}`$ the original endpoint Gram. By the direct value theorem and its positive Gram Hessian, $`D=2z w'(z)`$, $`3e=2D-w`$, $`Q>0`$ and

```math
          E(T)=\tfrac{\sqrt z}{3}(4zw'-w),\qquad
          6\sqrt z\,\frac{dE}{dz}=5D-w+8Q=3(D+e)+8Q .             \tag{NC5}
```

As $`z`$ decreases with duration the sign of the right side is the opposite of the duration slope.

At a match put $`h=H T^{2/3}=-e`$. On the short side of (NC2), (NC4) gives

```math
                    D/h\ \ge\ 2\sin u/(u-\sin u) ,
```

with $`u\le\theta`$. The right side is at least one for $`u\le\theta_*`$. This proves the short-side strict sign in (NC5). Also $`\theta_*<3\pi/4`$, by the defining equation and strict decrease of $`\sin u/u`$ on $`(0,\pi)`$. Hence $`\tau_{\theta_*}=\theta_*/(3\pi)<1/4`$.

## The other sign by a Jacobi field

Here we establish the opposite strict sign whenever $`HR/\kappa\le1`$ and $`T/P\ge3/4`$ at a match. The issue is to bound $`Q`$ from above. Write $`X(t)`$ for the scaled ejection, in centered mass-orthonormal coordinates. The scaling Jacobi field about the **regular** endpoint

```math
                     Z(t)=\tfrac12X(t)+\tfrac34(1-t)\dot X(t)
```

satisfies $`Z''=\nabla^2U(X)Z`$, with $`Z(1)=X(1)/2`$ and $`Z'(1)=-\dot X(1)/4`$. This follows by differentiating the similarity about $`t=1`$. Let $`f`$ go from zero to one, with $`f(0)=0`$, $`f(1)=1`$ and $`f(t)=O(t)`$ at zero. We use the piecewise smooth function specified below. The scaled endpoint factor in the variation $`X+\delta fZ`$ is $`1+\delta/2`$. Thus its endpoint Gram is $`(1+\delta/2)^2 z H_{\rm end}`$ and comparison with the minimum gives

```math
 \begin{aligned}
 Q+D/4 &\le\int_0^1
       \big(|(fZ)'|^2+\nabla^2 U(X)[fZ,fZ]\big)\,dt\\ &=-D/8+\int_0^1 f'^2 |Z|^2\,dt .
 \end{aligned}                                                     \tag{NC6}
```

At zero the cutoff variation is $`O(t^{2/3})`$ with derivative $`O(t^{-1/3})`$. The direct ejection approaches an equilateral normalized shape, so every gap stays bounded below by a positive multiple of $`t^{2/3}`$ near zero. Differentiation twice in $`\delta`$ is justified by an integrable bound $`O(t^{-2/3})`$ there. The Jacobi integration by parts has zero lower boundary term. In (NC5) the dilation then cancels, giving

```math
                 5D-w+8Q\le -3h+8\int_0^1 f'^2|Z|^2\,dt.           \tag{NC7}
```

Put $`u=1-t`$, $`s=1/64`$, $`v=s^{1/3}=1/4`$, and take $`f'(t)=u^{-2/3}/[3(1-v)]`$ for $`s\le u\le1`$, zero otherwise. Write $`J(u)=I(1-u)`$. The exact identity

```math
          |Z|^2=\tfrac14 J-\tfrac38 u J'
                            +\tfrac9{16}u^2(J''+2h)
```

uses $`2K=I''+2h`$. Two integrations by parts eliminate the entire interior moment integral:

```math
 \begin{aligned}
 B&=\int_s^1 u^{-4/3}|Z(1-u)|^2\,du\\ &=\tfrac{3}{4v}\left[J(s)-\tfrac34s J'(s)\right]
                          +\tfrac{27}{40}h(1-s^{5/3}).
 \end{aligned} \tag{NC8}
```

Here $`J(1)=J'(1)=0`$. The virial formula from the other end gives

```math
     J(s)-\tfrac34s J'(s)
      =j-\tfrac12sD+h s^2+2\int_0^s(s/4-u)U(X(1-u))\,du .
```

Let $`C=3(\pi^2\kappa^2/2)^{1/3}`$, the action of an equilateral ejection and return of unit duration. On **any** subinterval of length $`l`$ of the direct arc,

```math
                             \int U\,dt\le C l^{1/3}.               \tag{NC9}
```

Indeed stack the affine chord between the actual endpoints with the equilateral zero-to-zero arc of duration $`l`$ in extra spatial coordinates. The trial's kinetic action is the chord kinetic action plus that of the extra arc, and each gap is at least its counterpart in the extra arc. By Theorem G the actual arc minimizes even among such lifts, and its kinetic action is at least the chord kinetic action. This proves (NC9), also at the singular endpoint.

Since $`D=(w-3h)/2>-3h/2`$, the last integral in (NC8) after substitution is bounded using its positive part on $`[0,s/4]`$. In particular

```math
 B\le 3j+\left(\tfrac94 s+3s^2+\tfrac{27}{40}\right)h
                     +\tfrac32 s^{4/3} C
        < 3j+0.72h+0.006C.
```

Finally with $`x=HR/\kappa`$ and $`\tau=T/P`$,

```math
      \frac hC=\frac{\tau^{2/3}}3>0.27,\qquad
      \frac jC=\frac{2x^2}{3\pi^2\tau^{4/3}}<0.1
                   \qquad(x\le1,\ \tau\ge3/4).
```

Therefore $`B<(0.306/0.27+0.72)h<243h/128`$. Thus $`\int f'^2|Z|^2=B/[9(1-v)^2]<3h/8`$. Equation (NC7) proves the strict opposite sign.

## Counting and computing the launches

On each of the two time intervals under (NC1) every crossing of the level is simple and in the same direction. Two or more would require an intervening crossing in the opposite direction or a nonsimple zero. There is exactly one in each. The same sign argument gives at most one on the stated late interval under the larger bound. Distinct durations yield distinct velocities by uniqueness of the initial-value motion. The analytic inverse assertion follows from (NC5)–(NC7) and the implicit function theorem.

For constructive recovery, enumerate rational duration brackets with strict opposite signs, one with both ends below $`P/4`$ and one with both above $`3P/4`$. The direct velocity and energy at a positive duration are computable. Arbitrarily short such brackets exist by simplicity. Evaluate the direct velocity on those duration intervals with increasing accuracy. This computes both branches under the promise (NC1), even for nonalgebraic computable parameters. Determining whether a separately supplied real velocity is exactly one of them is still an equality test.

## The full range near an equilateral triangle

For each choice of masses and $`G`$ there is an open neighborhood of the equilateral shape on which the following description holds for **all** negative energies. The direct energy has just one stationary point, a nondegenerate minimum $`E_m<0`$. From $`E_m`$ to zero, excluding both ends, there are exactly two direct velocities. There is one at $`E_m`$ and none below. The two solutions coalesce with square-root separation in duration. The neighborhood can be chosen locally uniformly in the masses and $`G`$.

Here is the compactness detail. Set $`R=1`$ by similarity. For the equilateral triangle uniqueness forces the direct arc to be the radial one. The negative branch is parametrized by $`0<u<2\pi`$ with

```math
 H=\tfrac{\kappa}{2}(1-\cos u),\qquad
 T=\frac{u-\sin u}{\sqrt\kappa(1-\cos u)^{3/2}} .
```

The time is strictly increasing with positive derivative. For $`u<\pi`$ the sign reduces to that of $`2(1-\cos u)^2-3\sin u(u-\sin u)`$, positive since its derivative is $`(1-\cos u)\sin u-3\cos u(u-\sin u)`$, whose derivative is $`(1-\cos u)^2+3\sin u(u-\sin u)`$ on this interval. For $`u\ge\pi`$ the sign is immediate. Hence $`u=\pi`$ is the unique, quadratic minimum of $`E`$ there.

For nearby inputs the sign of the duration derivative at nonnegative energy follows from (NC5) and $`D>0`$. At negative energy with ratio in (NC1) we proved that the derivative never vanishes. All remaining candidate critical times stay in a compact positive interval. Indeed, for negative energy,

```math
           R^2/(2T)\le\int K\le\int U\le C T^{1/3},
           \qquad H T\le C T^{1/3}.
```

The constants are uniform locally and we need only $`H\ge x_*\kappa/R`$. The analytic chart for the direct endpoint includes the masses and $`G`$ as parameters, since its linear projections are separated by the imaginary axis and the same contraction constants work in a small parameter neighborhood. Thus on this compact interval the energy and its first two derivatives vary continuously in all inputs. The single simple zero of the derivative persists by the implicit function theorem, and compactness precludes any others. Scaling back and Taylor expansion prove the statement.

## Verified pairs at scalene starting triangles

The two-velocity solver (`two_direct.py`) bounds $`\theta_*`$ and $`x_*`$ by rational trigonometric series and interval bisection. It uses the two radial arrival times only to suggest search points. For every returned pair the two distinct sign changes are certified by the fixed-time comparison and its rational velocity enclosures. In particular the ratio cutoff is between $`0.8251830670950390`$ and $`0.8251830670950393`$. A finite search bracket for the long duration follows from $`H T\le C T^{1/3}`$, giving $`T/P\le3^{3/2}<6`$. If a numerical proposal fails it supplies no velocity enclosure.

The short branch admits an additional test. Throughout $`T<P/2`$ the radius increases in the ejection convention by (NC4). When $`x=HR/\kappa<1`$, apply (S1) with the energy factor bounded below by $`\sqrt{1-x}`$. For $`0\le a<b<\min(\sigma_{\rm eq},\sigma_{\rm end})`$, any intervening syzygy requires **two** traversals of this band. The height satisfies

```math
            |d\sigma|\le\sqrt{1-4\sigma^2}\,\|dY\| .
```

Indeed on the unit matrix sphere the determinant gradient is the cofactor projected onto the tangent plane, with squared norm $`1-4\sigma^2`$. The estimate extends to unsigned height. With $`L_b`$ the shell bound at $`b`$ and $`d_0`$ the terminal normalized potential, add the disjoint lower bounds

```math
   \sum_{[a,b]}\frac{b-a}{\sqrt{1-4a^2}}
          \sqrt{(1-x)\max(0,L_b-d_0)}
     \ \le\ \sqrt{d_0}-\sqrt\kappa .
```

Violation excludes every short history with an earlier alignment, including one through a binary.

Use these two inputs, listing planar positions and taking the center velocity as fixed.

* A has masses $`(3,4,5)`$, $`G=1`$, positions $`(1,3),(-2,-1),(1,-1)`$.
* B has masses $`(17,26,41)`$, $`G=1/378`$, positions $`(0,0),(1,0),(3/5,7/10)`$.

With 34 bands and 512 arcs per circle the left side exceeds the right by more than $`0.03`$ in both cases for every $`0<x\le0.826`$. Thus under (NC1) for A and B the short motion is the **only collapse of any kind** before $`P/2`$. The late count still concerns direct motions. The replay (`verify_negative_count.py`) also checks the two different signs of the initial radial velocity, inward for the short solution and outward for the long one in incoming time, on all four rows. Displayed times are within $`2\cdot 10^{-11}`$ of the respective exact times.

| Input | Energy | Short time | Long time |
|:---|---:|---:|---:|
| A | $`-8`$ | 1.38718679467 | 7.77012504698 |
| A | $`-9.9`$ | 1.57418907982 | 5.08280738879 |
| B | $`-3.5`$ | 1.02267905983 | 9.12022290735 |
| B | $`-5`$ | 1.18673527330 | 4.75461054267 |

Separate checks differentiate the comparison identities symbolically, enclose the numerical inequalities by rational arithmetic, and reject reused or mismatched branches.
