# Independent checks of the sideways velocity

[Physical problem](../../docs/Wave.md) · [Lean theorem](../../ThreeBody/SpaceFlyoutWaveRun.lean#L43) · [Full list of proofs](../../docs/AuditWave.md)

All three masses and the gravitational constant equal one. Start A at (300, 400), B at (−½, 0) and C at (½, 0). Their velocities are $`p(3/5,4/5)`$, $`(0,-k/2)`$ and $`(0,k/2)`$. The problem is to make the **limiting** signed angular momentum of the pair BC zero. For each $`p\ge1`$ there is exactly one such velocity in $`|k|\le 0.01`$. The tuned trajectory passes arbitrarily close to binary collision and stays collision-free at every finite forward time.

Lean proves a guarantee for every successful run of the [Lean calculator](../../WaveRun.lean). This folder contains the outputs and a second implementation in Python. The Python programs rely on the derivation below and on their arithmetic libraries. The trajectory test at the end is a numerical diagnostic.

## Reproducing the checks

From this folder, check the saved results in a few seconds with Python 3.12 and its standard library.

```sh
python3 -B check.py order6.txt order8.txt --ten order10.txt --twelve order12.txt --warm lean31.log --cross cross.txt --high high.txt
```

Expect 30 strict inclusions and 30 overlaps. For each of fourteen inputs the order-6 interval lies inside the initial estimate of radius $`2^{-31}`$ and the order-8 interval lies inside the order-6 interval. For speed one there are two more checks at orders 10 and 12. The last two columns in each `order*.txt` file are the exact rational endpoints. Overlap tests use the outward-rounded decimal endpoints in [cross.txt](cross.txt) and [high.txt](high.txt).

To recalculate the Lean outputs from the **repository root**, after [building the calculator](../../docs/Wave.md#reproduce-the-calculation), run

```sh
lake build ThreeBody.SpaceFlyoutTuneWarm
lake env lean --run KickRun.lean > kick.out
cmp kick.out checks/shooting/lean31.log
set -- p 1 1 p 5 4 p 2 1 p 5 1 p 10 1 p 20 1 p 31 1 e -2 3 e -1 2 e 0 1 e 1 1 e 2 1 e 10 1 e 319 1
for order in 6 8
do
  lake env lean --run WaveRun.lean 192 "$order" 6 "$@" > "order$order.out"
  cmp "order$order.out" "checks/shooting/order$order.txt"
done
lake env lean --run WaveRun.lean 224 10 6 p 1 1 > order10.out
cmp order10.out checks/shooting/order10.txt
lake env lean --run WaveRun.lean 240 12 7 p 1 1 > order12.out
cmp order12.out checks/shooting/order12.txt
```

For the Python calculations, return to **this folder**. The first command uses the standard library. For the rest install `python-flint==0.9.0` in a Python 3.12 environment.

```sh
PURE=1 python3 -B bracket.py --order 7 --speed 1 5 --energy
python3 -B compare.py --orders 6 8 10 < lean31.log > cross.out
cmp cross.out cross.txt
python3 -B bracket.py --order 12 --speed 1 5 --energy=-1/2 --places 36 > high.out
cmp high.out high.txt
python3 -B audit.py --order 12
python3 -B path.py --peri --order 10 --times 1 2 15 100
```

* [homology.py](homology.py) constructs polynomials with rational coefficients.
* [bracket.py](bracket.py) bounds the entire omitted tail using rational arithmetic. It intersects intervals with outward rounding at 240 bits. The width refers to the interval in $`k`$. Try `--speed 5/4 --energy` for one speed and no energy examples.
* [audit.py](audit.py) checks the polynomial derivative in a second engine using a real quadratic recurrence for the force. At order 12 the remainder vanishes. The test catches a changed force sign, a missing rotation and a changed coefficient. It also recomputes the launch with complex ball arithmetic and a larger error allowance.
* [compare.py](compare.py) checks three orders on all fourteen inputs. The inclusions are observations about these inputs. Higher orders can give wider bounds in other cases.
* [path.py](path.py) integrates the physical Jacobi variables with a change of time. It evaluates the proposed invariant before and after close encounters and compares two step sizes and orders. The displayed radii measure arithmetic uncertainty along an approximate trajectory. They exclude integration error.

For [forward and inverse rotation calculations](../wave/README.md), the same expansion checks velocities away from the tuned value. The separate distance program can calculate both branches for a specified gap.

## Safe intervals

For the [closest approach calculator](../../docs/Aiming.md), start in the repository root. The short checks compare three saved outputs with the intervals on which they depend. The last number is the request parameter $`b`$. The requested distance is $`2^{-2b}`$.

```sh
python3 -B checks/shooting/bands.py checks/shooting/order6.txt checks/shooting/band28.txt 28
python3 -B checks/shooting/bands.py checks/shooting/order8.txt checks/shooting/band33.txt 33
python3 -B checks/shooting/bands.py checks/shooting/order12.txt checks/shooting/band76.txt 76
```

[The checker](bands.py) covers these high-precision runs with $`b\ge10`$. It recalculates the rounding, cutoff and error bounds using Python fractions and an integer square root. It tries seven changes to the first row of each output and must reject all of them. It assumes that the corresponding interval from `WaveRun.lean` encloses the tuned velocity. The [physical implication](../../ThreeBody/SpaceFlyoutPeriProgram.lean#L83) comes from Lean.

For a fresh calculation, run

```sh
lake build ThreeBody.SpaceFlyoutPeriBox
set -- p 1 1 p 5 4 p 2 1 p 5 1 p 10 1 p 20 1 p 31 1 e -2 3 e -1 2 e 0 1 e 1 1 e 2 1 e 10 1 e 319 1
lake env lean --run WaveBand.lean 28 192 6 6 "$@" > band28.out
cmp band28.out checks/shooting/band28.txt
lake env lean --run WaveBand.lean 33 192 8 6 "$@" > band33.out
cmp band33.out checks/shooting/band33.txt
lake env lean --run WaveBand.lean 76 240 12 7 p 1 1 > band76.out
cmp band76.out checks/shooting/band76.txt
```

Allow about half an hour for all three runs on a machine similar to the one used here. The smallest allowed request (`8 0 0 0 p 1 1`) succeeds using a coarse estimate. With `40 0 0 0 p 1 1` the fast calculation reports insufficient precision. That failure gives no information about whether the requested launches exist.

## Exact normalized equations

Identify the plane with the complex numbers. A bar denotes conjugation and a dot denotes the ordinary time derivative. Put

```math
\begin{gathered}
x=C-B,\quad y=A-(B+C)/2,\\[5pt]
r=|x|,\quad R=|y|,\quad n=y/R,\\[5pt]
j=\mathop{\mathrm{Im}}\nolimits(\bar x\dot x),\quad H=\mathop{\mathrm{Im}}\nolimits(\bar y\dot y),\\[5pt]
h=|\dot x|^2/2-2/r.
\end{gathered}
```

Angular momentum conservation gives $`H=3(k-j)/4`$. Write $`dt/ds=r`$ and $`x=\xi^2`$ with the continuous branch $`\xi(0)=1`$. On the unique target trajectory $`r>0`$, so this square root exists along every finite interval. Write $`F_{\rm phys}`$ for the perturbing acceleration of the pair. The equations are

```math
\begin{gathered}
|\xi_s|^2=1+hr/2,\\[5pt]
\xi_{ss}=h\xi/2+r\bar\xi F_{\rm phys}/2,\\[5pt]
h_s=2\mathop{\mathrm{Re}}\nolimits(\overline{\xi\xi_s}F_{\rm phys}).
\end{gathered}
```

These identities follow by differentiating $`x=\xi^2`$ and using $`\ddot x=-2x/r^3+F_{\rm phys}`$. Use the half-angle rotation $`q^2=\bar n`$ with $`q(0)=(2-i)/\sqrt5`$. Introduce

```math
\begin{gathered}
L=\sqrt{-h/2},\quad \ell=1/L,\quad d\tau/ds=L,\\[5pt]
u=Lq\xi,\quad v=q\xi_s,\quad \rho=|u|^2,\\[5pt]
Z=\ell^2/R,\quad S=\ell\dot R,\quad K=3k/(4\ell).
\end{gathered}
```

Then $`|u|^2+|v|^2=1`$ and $`j=2\ell\mathop{\mathrm{Im}}\nolimits(\bar u v)`$. Put $`\Theta=H/\ell=K-\tfrac32\mathop{\mathrm{Im}}\nolimits(\bar u v)`$. For $`w=Zu^2/2`$ define

```math
\begin{gathered}
P(w)=\frac{1-w}{|1-w|^3},\quad F=Z^2(P(w)-P(-w)),\\[5pt]
G=-\tfrac32 Z^2\mathop{\mathrm{Re}}\nolimits(P(w)+P(-w)).
\end{gathered}
```

In particular $`F=\ell^4\bar nF_{\rm phys}`$. A attracts C along $`y-x/2`$ and B along $`y+x/2`$, which fixes the sign of the difference. Let $`\chi=\mathop{\mathrm{Re}}\nolimits(\overline{uv}F)/2`$ and let $`\psi`$ be the exterior angle. A prime now denotes a derivative in $`\tau`$. The subscript on $`j_s`$ still denotes the derivative in $`s`$. Direct differentiation gives

```math
\begin{aligned}
\ell'&=\ell\chi, & \psi'&=\rho\Theta Z^2,
\\ u'&=v-\chi u-i\psi'u/2, &
v'&=-u+\rho\bar u F/2-i\psi'v/2,
\\ Z'&=2\chi Z-\rho S Z^2, &
S'&=\chi S+\rho(G+\Theta^2Z^3),
\\ K'&=-\chi K,& j_s&=\rho\mathop{\mathrm{Im}}\nolimits(\bar u^2 F).
\end{aligned}
```

For example, $`q'=-i\psi'q/2`$. The last term in $`S'`$ comes from $`H^2/R^3`$ in the radial acceleration. Both the frame and the scale change with the orbit.

## Cancellation through a chosen finite order

Here the letters $`A,B,C,D`$ stand for the oscillator variables $`A=u+iv`$, $`B=u-iv`$, $`C=\bar A`$ and $`D=\bar B`$. The order-zero oscillator differentiates a monomial with exponents $`a,b,c,d`$ by multiplying it by $`i(-a+b+c-d)`$. Let $`\Pi`$ keep only terms for which this multiplier is zero. Since $`AC+BD=2`$, the constant mode of $`\rho`$ is $`1/2`$ and its oscillating part is $`(AD+BC)/4`$.

Look for a corrected angular momentum

```math
I_N=j+\ell \sum_{m=2}^N Z^m P_m(A,B,C,D,S,K).
```

Only integer powers occur. Negative powers of $`S`$ are allowed. Compute the derivative in $`s`$. The factor $`\ell`$ cancels $`d\tau/ds`$ and its derivative contributes $`\chi`$ to each coefficient. The part that raises the degree in $`Z`$ from $`m`$ to $`m+1`$ multiplies the coefficient by $`-m\rho S`$. Suppose all terms up to degree $`n-1`$ have canceled, with the zero mode at $`n-1`$ still unset. If the current degree-$`n`$ coefficient in the derivative is $`R_n`$, set

```math
\Pi P_{n-1}=\frac{2\Pi R_n}{(n-1)S}.
```

The remaining coefficient becomes $`(1-\Pi)R_n-2(\rho-1/2)\Pi R_n`$. Its average is zero. On each nonzero frequency $`h`$ multiply this remainder by $`i/h`$ to get the oscillating part of $`P_n`$. This cancels the derivative at that order. Start at $`n=3`$ with only the torque term and end at $`n=N`$, leaving the final average zero. The calculation only uses a finite sum.

For the force use $`P(w)=(1-w)^{-1/2}(1-\bar w)^{-3/2}`$ in the unit disk. The scalar coefficients of these series are $`c_m=\binom{2m}{m}/4^m`$ and $`(2m+1)c_m`$. Their convolution sums to $`m+1`$ by the expansion of $`(1-w)^{-2}`$. As a cross-check, set $`Q=|1\pm w|^2`$ and differentiate $`b=Q^{-3/2}`$ in the variable $`Z`$. This gives $`2Q b_Z+3Q_Z b=0`$. The second engine expands $`j/\ell`$ explicitly and checks the remainder modulo $`i^2+1`$, $`S S^{-1}-1`$ and $`AC+BD-2`$.

## Bounding the derivative to infinity

The [bounds on the chosen orbit](../../docs/AuditWave.md) use `Chosen.tiny_spin`, `tiny_k`, `near_energy`, `out_close`, `fast_pace` and `Slow.Trial.forward`. In particular

```math
 \begin{gathered}
|j|,|k|\le 1/200000,\quad |h+2|\le 1/200000,\\[5pt]
|\dot R-p|\le 61/10000,\\[5pt]
R\ge500+0.99pt,\quad t\ge s/4.
\end{gathered}
```

Thus $`\ell^2\le1.0001`$. The identities $`|A|^2,|B|^2=1\mp j/\ell`$ bound each oscillator variable by 1.00001 in modulus. We also have $`|K|,|\Theta|\le10^{-5}`$. Use a speed interval $`[p_-,p_+]`$, the bounds $`S\in[0.98p_-,1.02p_+]`$ and

```math
 \begin{gathered}
Z\le Z_* \,b(s),\\[5pt]
Z_* = 1.0001/500,\quad b(s)=500/(500+0.24 p_-s).
\end{gathered}
```

For terms starting at degree $`d`$ in $`Z`$, take the first $`m\ge\max(0,d-2)`$ of the matching parity, odd for $`F`$ and even for $`G`$. For $`z=Z_*/2`$ the sum from $`m`$ upward is bounded by

```math
 \mathcal T_d=c\, Z_*^2 z^m(m+1-mz)/(1-z)^2
```

with $`c=2`$ for $`F`$ and $`c=3`$ for $`G`$. This includes all higher indices regardless of parity. Denote these bounds by $`F_d`$ and $`G_d`$.

For a monomial in $`P_n`$ let $`m`$ be the sum of its four oscillator exponents, $`e`$ the signed exponent of $`S`$ and $`f`$ the exponent of $`K`$. Bound its magnitude by the absolute coefficient times $`1.00001^m`$, the upper bound on $`S^e`$ and $`(10^{-5})^f`$. With $`d=N+1-n`$, multiply by $`Z_*^n`$ and the following sum. Omit pure powers of $`Z`$ of degree less than $`d`$.

* $`n Z_* S_{\max}`$ for the linear shift.
* $`|e|(G_d+\Theta_{\max}^2 Z_*^3)/S_{\min}`$ from the derivative of $`S`$.
* $`m(F_d+\Theta_{\max}Z_*^2/2)`$ from the $`\chi u`$, force and rotation contributions. Each partial derivative removes one oscillator variable whose bounding radius is at least one. The $`\chi`$ and force terms each use at most $`F_d/2`$ since $`|u|,|v|\le1`$.
* $`|1+2n+e-f|F_d/2`$ for the remaining scale derivatives.

Add $`F_{N+1}`$ for the torque. Every omitted term has at least $`N+1`$ powers of $`Z`$. If this total is $`B`$, then $`|dI_N/ds|\le B b(s)^{N+1}`$. Integration gives $`500B/(0.24p_-N)`$. Every correction vanishes at infinity and the chosen orbit has $`j_\infty=0`$.

## Reading the launch

At time zero $`L=\sqrt{1-k^2/4}`$, $`u=Lq`$, $`v=ikq/2`$, $`A=(L-k/2)q`$ and $`B=(L+k/2)q`$. Every monomial has even oscillator degree, so all phase factors reduce to rational complex powers of $`(3-4i)/5`$. The fixed-energy input uses

```math
 p^2 =3\left(E+1+\frac{2}{\sqrt{998801}}+\frac{2}{\sqrt{1001201}}-k^2/4\right).
```

Begin with $`|k|\le1/200000`$. If an interval contains the true $`k`$, then evaluating the **negative** sum of the launch corrections over it and adding the two-sided derivative allowance encloses $`k`$ again. The Python method intersects the two intervals and repeats. Every finite intersection remains valid. At large speeds or orders the bound may become uninformative. All stopping decisions use exact comparisons.
