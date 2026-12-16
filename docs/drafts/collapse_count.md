# How the number of launches changes

[Subject index](README.md#earlier-lineups-and-exact-decisions) · [Reader’s guide](../ResearchMap.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

<details>
<summary>Definitions and results used below</summary>

* [C · Action, straight paths and the first lineup](collision_minimizers.md)
* [J · Counting launches at nonnegative energy](all_collapses.md)
* [S1–S4 · Excluding an earlier lineup](shape_barrier.md)

</details>

Fix $`G=1`$, unit masses and the triangle

```math
              (0,0),\quad (1,0),\quad (1/2,H),\qquad
                  0 < H<\sqrt3/2 .
```

We fix zero center velocity. A launch means a choice of all three velocities at this triangle giving total collision at a finite future time. We allow spatial velocities, earlier line-ups and regularized binaries. The time is unspecified. In this section we call a launch symmetric if it stays isosceles about the same axis in centered coordinates.

**Theorem K.** At every energy $`E\ge0`$, **all** collapse launches for this triangle are symmetric. None has an intervening binary. At $`E=0`$ there is a strictly decreasing sequence of heights $`H_1,H_2,\ldots\to0`$ such that the exact number is

```math
 N(H)=1+2\,\#\{j:H_j>H\}+\#\{j:H_j=H\}.
 \tag{K1}
```

In particular

```math
          N(H)=\frac{2}{\pi}\sqrt{\frac{51}{5}}\log(1/H)+O(1)
                    \quad(H\downarrow0).
```

Every positive odd number occurs at a regular placement. At each positive even count a pair of branches meets. For each odd count there are open sets of **fully unequal** masses and scalene triangles giving exactly this count, at zero energy and at any prescribed positive energy, allowing the triangle size to vary.

The oscillatory approach to Euler in the isosceles problem is classical. See for example the collision manifold and connecting orbits in [Moeckel and Montgomery](https://www-users.cse.umn.edu/~rmoeckel/research/allRealized10.pdf#page=8). The key counting issue is to exclude all the other, potentially asymmetric, histories. Merely following one symmetric trajectory would supply only a lower bound.

## A region that every candidate must avoid

Follow each possible motion from ejection to the specified endpoint. The angular momentum vanishes. Use the mass columns $`x=(q_2-q_1)/\sqrt2`$ and $`y=\sqrt{2/3}(q_3-(q_1+q_2)/2)`$. Put $`Y=(x,y)/r`$ and $`A=Y^tY`$. The unit shape sphere has coordinates

```math
    n=(A_{11}-A_{22},2A_{12})=\rho(\cos\phi,\sin\phi),
    \qquad z=2\det Y,\qquad \rho^2+z^2=1 .
```

The horizontal shape metric is one quarter the unit sphere metric. The three squared normalized gaps are $`1+\rho\cos(\phi-2\pi j/3)`$ for $`j=0,1,2`$. Write $`V=\mathcal U`$ for the sum of their inverse square roots. At fixed $`0<\rho\le1`$, $`V`$ is smallest on the Euler meridians $`\phi=0\bmod 2\pi/3`$, largest on the binary meridians $`\phi=\pi/3\bmod 2\pi/3`$ and strictly monotone between. In fact the sum and the second elementary symmetric function of the three squared gaps are fixed. Their product is $`1-3\rho^2/4+\rho^3\cos(3\phi)/4`$. At distinct positive roots $`a_i`$ of the corresponding monic cubic, differentiation of $`\sum f(a_i)`$ with respect to the product gives

```math
            \sum_i f'(a_i)/\prod_{j\ne i}(a_i-a_j)<0,
             \qquad f(t)=t^{-1/2}.
```

This is a second divided difference of $`f'`$, negative by $`f'''<0`$. Limits handle repeated roots. The endpoint lies on the Euler meridian $`\phi=0`$ and has every normalized gap at least $`1/\sqrt2`$. Therefore on **every** prefix by (S1)

```math
                 3\le d\le V_{\rm end}\le5/\sqrt2<3.536 .
 \tag{K2}
```

We give details of four strict numerical inequalities in the proof. They use only rational interval arithmetic and square roots. The complete independent calculation is [verify_sector.py](../../checks/research/verify_sector.py). There is no trajectory integration in this part.

* At a first line-up, $`d>3.40`$. Take spherical distance $`\theta`$ from the initial equilateral pole, $`u=\tan(\theta/2)`$. On the way to the line $`u`$ runs from 0 to 1. Shape length is at least $`|du|/(1+u^2)`$ and

```math
             V\ge(1+\rho)^{-1/2}+2(1-\rho/2)^{-1/2},
                    \qquad \rho=2u/(1+u^2).
```

  This lower bound increases with $`u`$. On each of 1000 equal steps use its left value and half-length lower bound $`\ell=\Delta u/(2(1+u_{\rm right}^2))`$.
* For **any** one normalized gap $`s`$ falling from 1 towards $`0.30`$, use

```math
             V\ge f_0(s)=1/s+2/\sqrt{(3-s^2)/2},
              \qquad \|dY\|\ge |ds|/\sqrt{2-s^2}.
```

  The first follows by convexity and the sum of squared gaps. The second follows by taking the corresponding Jacobi column, whose norm is $`s/\sqrt2`$, on the unit sphere. Here $`f_0`$ decreases up to 1. Use steps $`1/1000`$ with the potential at the larger $`s`$ and the length density at the smaller $`s`$. At $`s=0.30`$ one obtains $`d>3.45`$.

For both estimates start with $`p\le\sqrt3`$, rounded down. If $`y`$ is the final $`\sqrt d`$ on a step, $`p`$ a lower bound at its start, $`b`$ the potential floor and $`\ell`$ a lower bound for **half** its shape length, (S1) gives $`y\ge p+\ell\sqrt{\max(0,b-y^2)}`$. For $`b>p^2`$ a lower bound is

```math
                   \frac{p+\ell\sqrt{(1+\ell^2)b-p^2}}{1+\ell^2}.
```

The verifier rounds down and tests the squared inequality. For $`b\le p^2`$ retain $`p`$. These estimates require no monotone shape coordinate. Stop at the first passage of the next level, taking the last previous-level time before it. The intervals are disjoint and $`\sqrt d`$ is nondecreasing. At a limiting initial pole use continuity.

* A visit to $`s\le0.30`$ would need a return to $`s=0.40`$. Since $`f_0(0.40)>4.17`$, this costs at least $`0.05\sqrt{(4.17-3.536)/2}`$ in $`\sqrt d`$ by (S1). Added to $`\sqrt{3.45}`$ this exceeds $`\sqrt{3.536}`$. Thus no such visit is possible, excluding every binary.
* A minimum in $`[0.30,0.61]`$ is impossible as well. Let $`s=\sqrt2\sin\alpha`$ and $`\psi`$ be the angle of the two Jacobi vectors with that pair chosen first. The shape metric is $`d\alpha^2+\sin^2\alpha\cos^2\alpha\,d\psi^2`$. At an interior minimum the angular equation gives

```math
 0\le\alpha''=V_\alpha+(\cot\alpha-\tan\alpha)\|w\|^2,
 \qquad
 d\le V+\frac{s(2-s^2)}{4(1-s^2)}V_s .
 \tag{K3}
```

  Indeed in the $`\tau`$ equation the damping term is $`-v\alpha'/2`$, zero at the minimum, and $`\|w\|^2=2(V-d)`$. The other two squared gaps are $`A_0\pm B_0\cos\psi`$ with $`A_0=(3-s^2)/2`$, $`B_0=\sqrt3\,s\sqrt{2-s^2}/2`$. Both $`V`$ and its partial derivative $`V_s`$ are largest at $`|\cos\psi|=1`$. For $`V_s`$ this follows by differentiating the two terms. The positive coefficient $`-A_0'`$ multiplies a sum of inverse cubes increasing in the separation. The positive $`B_0'`$ multiplies $`|\cos\psi|`$ times the increasing difference of inverse cubes. For the right side of (K3) use intervals of width $`1/5000`$. The lower bound for $`d`$ is taken at the first arrival at the larger endpoint of each band.

| Band for the minimum | Upper bound in (K3) | Lower bound for $`d`$ |
|:---|---:|---:|
| $`[0.30,0.35]`$ | $`3.37`$ | $`3.39`$ |
| $`[0.35,0.40]`$ | $`3.20`$ | $`3.33`$ |
| $`[0.40,0.55]`$ | $`3.10`$ | $`3.17`$ |
| $`[0.55,0.61]`$ | $`3.10`$ | $`3.13`$ |

Both ends of the trajectory have gaps above $`0.61`$, so all normalized gaps stay strictly above $`0.61`$.

## Why symmetry is forced

From first contact onwards $`d>3.40`$. At either equilateral pole $`V=3`$, and on any binary meridian $`V=f_0(s)`$ for its shortest side $`s\le1`$. There $`V\le f_0(0.61)<3.39`$ by the gap bound. These are impossible since $`V\ge d`$. Before or at first contact, a visit to an isosceles meridian forces the whole motion symmetric by uniqueness of the minimizing Gram arc and invariance under exchanging the two labels. A Gram path fixed by that exchange has orthogonal Jacobi columns, so the zero-spin lift is on fixed axes. Ordinary continuation preserves the symmetry. A return to an equilateral pole would force the equilateral homothety.

Suppose the path were asymmetric. In the initial sector between an Euler and a binary meridian the equation is

```math
                (\sqrt r\,\rho^2\phi')'=4\sqrt r\, V_\phi .
```

Its left primitive tends to zero at ejection because $`\rho|\phi'|\le2\|w\|`$. Thus $`\phi`$ moves strictly away from the Euler edge toward the binary edge, and it continues to do so while in the sector, even after crossing the equator. It cannot leave through the binary edge or the pole after first contact. It cannot reach the required Euler meridian. This proves symmetry. With fixed axes the base never vanishes, and in signed Jacobi angle the motion starts at one of the two poles. Going outside the two poles would require returning through a pole or a vanishing base. Both are excluded. This proves the first assertion of Theorem K.

## From one orbit to every zero-energy launch

In the symmetric plane take $`|x|/r=c=\cos\theta`$, $`y_{\rm signed}/r=s=\sin\theta`$, $`-\pi/4<\theta<\pi/4`$. The height at base one is $`\sqrt3\,|\tan\theta|/2`$. Now $`w=\theta'`$ is signed. The zero-energy equations are

```math
 \begin{gathered}
  V=\frac1{\sqrt2\,c}+\frac{2\sqrt2}{\sqrt{1+2s^2}},\qquad
   v^2+w^2=2V,\qquad r'=rv,\\ \theta'=w,\qquad w'=V_\theta-vw/2,\qquad v'=w^2/2 .
 \end{gathered}
 \tag{K4}
```

Choose the initial pole $`\theta=\pi/4`$, allowing a later reflection of the whole trajectory. Until $`\theta=0`$, $`w`$ is strictly negative since $`V_\theta<0`$ and $`(\sqrt r\,w)'=\sqrt r\,V_\theta`$. Up to translation of $`\tau`$ there is exactly one initial shape trajectory, by direct uniqueness and similarity. The first equator hit is ordinary. The positive $`v`$ increases strictly and is bounded above by $`v_E=\sqrt{5\sqrt2}`$. It cannot reach either pole again since $`v^2/2>3`$. For any late tail the solution is in a compact regular region, with $`w\to0`$ by integrability of $`w^2`$ and bounded derivative, and $`w'\to0`$ by bounded second derivative. Only $`\theta=0`$ is possible as limit. It cannot be attained with $`w=0`$ in finite time by uniqueness.

The linearization there is a damped focus. Below we give a quantitative proof of indefinite rotation. There is precisely one turn $`w=0`$ between successive zeros of $`\theta`$, since all turns at a given sign of $`\theta`$ have the same strict direction by (K4). Let $`H_j`$ be the height at the $`j`$-th turn after the first line-up. These decrease strictly to zero by increase of $`v`$ and strict decrease of $`V`$ with $`|\theta|`$. Each passage through the requested height can be placed uniquely at the specified triangle by reflection, similarity and alignment. Two visits cannot give the same velocity, since they have different $`v`$. The first descent contributes one launch. Each excursion after a line-up contributes two if its maximum exceeds the target, one at equality and zero otherwise. This proves (K1).

### Regularity in the full problem

It matters that the other shape direction can also vary. At the positive pole the initial longitude is a smooth parameter of the ejections by the local chart of Theorem C. Vary it through the Euler meridian, taking equal small initial latitude. Write $`\widehat V(n)`$ for the normalized potential as a function of the two disk coordinates. Along the meridian $`n=(x_0,0)`$ with $`x_0=\cos(2\theta)`$, the transverse variation $`b=\delta n_2`$ obeys

```math
 b''+\tfrac v2 b'=
          \big[4(\widehat V_{22}-x_0\widehat V_1)-4w^2\big]b .
 \tag{K5}
```

Indeed project $`4\nabla\widehat V`$ onto the unit sphere tangent space, and include the normal acceleration $`-4w^2(n,z)`$ and damping. This derivation remains valid on the equator. The right coefficient is strictly positive. For $`0\le x_0\le1`$,

```math
 \widehat V_{22}=\tfrac98(1-x_0/2)^{-5/2},\qquad
 x_0\widehat V_1\le\tfrac{x_0}2(1-x_0/2)^{-3/2},
 \quad \widehat V_{22}-x_0\widehat V_1\ge9/8>2(5/\sqrt2-3)\ge w^2 .
```

The penultimate lower bound follows, for $`t=x_0/2`$, from $`1-(1-t)^{5/2}\ge t`$. The longitude variation has $`b,b'>0`$ on a sufficiently small latitude with suitable sign. Indeed in the smooth polar chart $`b=\rho(1+O(\rho))`$ and $`b'=\lambda\rho+O(\rho^2)`$, $`\lambda>0`$. The positive coefficient and the integrating factor $`\sqrt r`$ keep $`b>0`$ throughout.

Together the longitude, stage on the orbit, size by similarity, and planar rotation give four smooth variations through collapsing states. At a nonturning visit they project independently to the four placement variables, by (K5) and $`\theta'\ne0`$. This proves regularity in Theorem J. At a turning visit the directional derivative along the meridian vanishes while the second derivative does not. Locally one can take $`n_2`$ as the transverse coordinate and fix size and orientation. At $`n_2=0`$ this reduces to the meridian by (K5), giving the ordinary two-branch fold. Thus every positive odd count persists, including for strictly unequal masses, nonsymmetric shapes and small positive energy. Under Newtonian scaling by $`a`$ the energy is divided by $`a`$, giving the statement for any specified positive energy. This persistence gives open neighborhoods without specifying their numerical widths.

## An infinite sequence controlled from a finite interval

Put $`u=s'=cw`$, $`\eta=7/\sqrt2`$, $`\gamma=v_E/4`$, $`\omega=\sqrt{\eta-\gamma^2}`$ and

```math
            y=\omega s,\quad z_0=u+\gamma s,\quad R^2=y^2+z_0^2 .
```

Then $`\gamma/\omega=\sqrt{5/51}`$ and

```math
 \begin{split}
 y'&=-\gamma y+\omega z_0,\qquad
 z_0'=-\omega y-\gamma z_0+F,\\ F&=s\left[\frac1{\sqrt2 c}-\frac{4\sqrt2 c^2}{(1+2s^2)^{3/2}}
                       +\frac7{\sqrt2}-w^2\right]+(v_E-v)u/2 .
 \end{split}
```

For $`R\le1/10`$ one has $`|F|\le6R^3`$. In detail $`|s|\le R/2`$, $`|u|\le\sqrt{1+(\gamma/\omega)^2}R<1.1R`$, $`w^2\le1.3R^2`$. Use $`1/c-1\le s^2`$, $`1-c^2/(1+2s^2)^{3/2}\le4s^2`$, $`0\le V(0)-V(\theta)\le2\sqrt2 s^2`$ and
$`v_E-v=(2(V(0)-V)+w^2)/(v_E+v)\le1.1R^2`$.
Writing $`y=R\sin\alpha`$, $`z_0=R\cos\alpha`$ gives

```math
            |(\log R)'+\gamma|\le6R^2,\qquad
                        |\alpha'-\omega|\le6R^2 .
```

Thus $`R`$ decreases, the region is invariant and the phase increases indefinitely. Turns $`u=0`$ are separated in phase by exactly $`\pi`$ and have $`R=\sqrt\eta|s|`$. From any such turn $`k`$ with $`R_k\le1/10`$, integrate the derivative of $`\log R+(\gamma/\omega)\alpha`$ using $`R\le R_k e^{-(\gamma-6R_k^2)(\tau-\tau_k)}`$. For **every** $`j\ge0`$ this yields

```math
 \left|\log(|s_{k+j}|/|s_k|)+j\pi\sqrt{5/51}\right|
        \le (1+\gamma/\omega)\frac{6R_k^2}{2(\gamma-6R_k^2)}
        =:\epsilon_k .
 \tag{K6}
```

This proves the growth law of Theorem K. $`\square`$

The target sine is $`s_H=2H/\sqrt{3+4H^2}`$. Suppose $`H<H_k`$ and the two numbers $`(\log(|s_k|/s_H)\pm\epsilon_k)/(\pi\sqrt{5/51})`$ lie strictly between the same consecutive integers $`j,j+1`$. Then $`N=1+2(k+j)`$ exactly. No assumption of linear motion for the rest of the trajectory enters that conclusion.

## Certified examples

The [counting code](../../checks/src/isosceles_collapse.py) uses an action certificate for the direct launch at $`H=1/10`$. Its duration is bracketed within $`10^{-24}`$ of $`0.157594791410276278391304`$. This point is strictly before the first crossing, so the computed interval of (K4) starts at an ordinary point. For time reconstruction let $`b=t/r^{3/2}`$, so $`b'=1-3vb/2`$. Including $`1/c`$ and $`(1+2s^2)^{-1/2}`$ makes the system polynomial over $`\mathbb Q(\sqrt2)`$. With 336 fractional bits the verifier (`verify_collapse_count.py`) isolates the first six line-ups and six turns on meshes of widths $`1/16`$ and $`1/20`$ in $`\tau`$ over length $`35/4`$. It proves $`H_1\in(0.13314,0.13315)`$, $`H_2\in(0.04797,0.04798)`$, $`H_6\in(0.0009326,0.0009328)`$ and $`\epsilon_6<0.000035`$. For logarithms use powers of two and the series $`2\mathop{\mathrm{atanh}}\nolimits((x-1)/(x+1))`$ on $`1\le x\le2`$, with geometric tail. Machin's formula and alternating remainders enclose $`\pi`$. If a threshold overlaps a bound the numerical method returns unresolved.

| Height $`H`$ | Number of distinct collapse launches |
|:---|---:|
| $`10^{-1}`$ | 3 |
| $`10^{-2}`$ | 7 |
| $`10^{-3}`$ | 11 |
| $`10^{-4}`$ | 17 |
| $`10^{-6}`$ | 25 |
| $`10^{-12}`$ | 53 |
| $`10^{-100}`$ | 465 |
| $`10^{-1000}`$ | 4,679 |
| $`10^{-10^6}`$ | 4,681,615 |
| $`10^{-10^9}`$ | 4,681,617,171 |

The last rows count launches analytically from the six turns. They do not require integration through billions of encounters or constructing a denominator with a billion digits. At $`H=1/10`$ the three incoming velocities can be written as $`(-a/2,-b/2),(a/2,-b/2),(0,b)`$. Here $`a`$ is the rate of change of the base length and $`b`$ is the apex velocity in the center frame. The entries are rounded and specify distinct certified intervals, rather than exact decimal initial data.

| Earlier line-ups | $`a`$ | $`b`$ | Time to total collision |
|---:|---:|---:|---:|
| 0 | $`-4.411183450049`$ | $`0.277339371570`$ | $`0.157594791410`$ |
| 1 | $`-4.340361003561`$ | $`-0.532465075480`$ | $`0.153290402850`$ |
| 1 | $`-4.432539743719`$ | $`-0.118155591500`$ | $`0.151808156419`$ |

The two single-crossing launches occur on opposite sides of the same turning point of the ejection. One starts its inward journey by getting flatter in proportion to its base. The other starts by growing taller in proportion to the shrinking base, then flattens and crosses much later. This is why a count based only on the number of crossings can miss a velocity.
