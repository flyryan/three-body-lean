# Predicting a binary separation after escape

[Forecasts](README.md) · [Count for 3–4–5](Burrau.md) · [36–77–85](Second.md) · [Checks](Checks.md)

One verified state can bound the distance between the remaining two bodies hundreds of time units later. We give the numbers for 3–4–5 and derive the general estimate below. First, here is why an earlier sufficient test cannot be applied directly.

## Notation

Label the lightest body A and the others B and C. Time is in the original physical units for each right triangle. The vector from body B to body C is $`x`$, and $`y`$ runs from their barycentre to A. Write $`\mu=G(m_B+m_C)`$, $`J=x\times\dot x`$.

## Direct test

Stefan Ernst's [TB-51](https://github.com/stefan-ernst/three-body/blob/5358a6f57ece08c393aeb282a3efa200ffa5bb39/PRIOR_WORK.md#L8081-L8122) explains the idea of evaluating a surviving pair at a chosen date from its launch ellipse and a scalar Kepler residual. His [single-date estimate](https://github.com/stefan-ernst/three-body/blob/5358a6f57ece08c393aeb282a3efa200ffa5bb39/foundation/Survivor.lean#L53) uses an explicit set of sufficient conditions. The [guide](https://github.com/stefan-ernst/three-body/blob/5358a6f57ece08c393aeb282a3efa200ffa5bb39/GUIDE.md#L246-L269) and [worked example](https://github.com/stefan-ernst/three-body/blob/5358a6f57ece08c393aeb282a3efa200ffa5bb39/foundation/SurvivorExample.lean) use a very large initial distance. The [corrected-energy follow-up](https://github.com/stefan-ernst/three-body/blob/5358a6f57ece08c393aeb282a3efa200ffa5bb39/foundation/CorrectedTide.lean#L47-L50) also takes a launch of that type. We checked these conditions against the two escaping triangles.

The [launch condition](https://github.com/stefan-ernst/three-body/blob/5358a6f57ece08c393aeb282a3efa200ffa5bb39/foundation/Survivor.lean#L17-L22) includes squared eccentricity at most $`9/16`$. The [box](https://github.com/stefan-ernst/three-body/blob/5358a6f57ece08c393aeb282a3efa200ffa5bb39/foundation/TidalBudget.lean#L19-L25) includes $`\mu\le2`$, reserve $`j^2/(2\mu)\ge1/64`$ and outward speed lower bound $`v\ge1`$. These assumptions are sufficient for that analysis. Failing one of them leaves room for a different estimate.

**Neither triangle can pass this test for its surviving pair**, even allowing arbitrary consistent changes of units. The date in the second column is the time of the certified state. Squared eccentricity has the indicated lower bound at **every** later instant including that date. The last column bounds the upper limit of $`\lVert J\rVert\lVert\dot y\rVert/\mu`$.

| Masses | Date | Squared eccentricity at least | Upper limit at most |
|---|---:|---:|---:|
| 3, 4, 5 | 72 | 1751/1800 | 7/60 |
| 36, 77, 85 | 67 | 104129/104976 | 517/6480 |

To check the first inequality, use $`e^2=1+2E_B\lVert J\rVert^2/\mu^2`$ with the published persistent bounds on specific binary energy and angular momentum. For the second, use the same spin bound and the upper limit of outer speed from conservation of energy. Any successful launch at any earlier or later date for this surviving pair would enforce $`\lVert J\rVert\lVert\dot y\rVert/\mu\ge jv/\mu\ge1/8`$ at all subsequent times. Even the larger entry $`7/60`$ is strictly less. The product criterion alone excludes a launch under those restrictions. A change of length and speed units by factors $`a,b`$ multiplies both numerator and denominator by $`ab^2`$. The proof needs only agreement of that dimensionless quantity along an unbounded sequence of dates on the triangle’s clock. This includes a change of units or a shift of the time origin. It also applies to the published spatial perturbations.

[Profile](Ephem/Profile.lean) · [units and temporal obstruction](Ephem/Scale.lean) · [numerical comparison](Ephem/Exclusion.lean) · [the two unconditional triangle families](EphemCases.lean). The Lean comparisons are against explicit mathematical inequalities taken from the source, with no import or replay of Ernst's repository.

## Three dates in each direction

Take gravity one, masses 3, 4 and 5, positions $`(1,3,0),(-2,-1,0),(1,-1,0)`$ and zero velocities. Allow **each** of the 18 coordinates of position and velocity to change by at most $`2^{-1200}`$. For the resulting unique maximal motion let $`r(t)`$ denote the separation between 4 and 5. All date-specific bounds are strict. The global lower bound includes equality. Both types of bound apply at **both** signs of the indicated physical time, including at nonplanar starts.

| Absolute time | Lower bound | Upper bound |
|---:|---:|---:|
| 999.8682 | at least 1/2500 globally | 0.284 |
| 1000 | 0.647 | 0.803 |
| 1000.2983 | 1.095 | 1.102 |

The closed Lean statements are [Ephem.rest and Ephem.spatial](EphemResult.lean). [Dates](Ephem/Dates.lean) applies the finite estimate twice, reversing the **initial velocity** in the second application. It never assumes that a perturbed orbit retraces itself. Lean verifies the tightened state at time 72. The remaining bounds use no trajectory samples or fitted phase. A [separate calculation](Second.md) gives six dates in each direction for 36–77–85.

### Which information from the first 72 units is needed?

The coarse published endpoint alone loses too much information for the frequency calculation. [The generator](ephem_tile.py) reads our final packed integer polynomial and proposes a smaller rational box. It retains the first 81 proof blocks unchanged and changes the final target of the remaining eight steps. [Eight kernel reductions](EphemTightBlock.lean) and [the join](EphemTightJoin.lean) verify this proposal. On each run at elapsed time 72 the enclosing [box](Ephem/Fine.lean) has radius $`10^{-14}`$ in both position and velocity, in the maximum of the three Euclidean body norms. For the past this velocity is measured with respect to the reversed clock.

## Estimating the oscillation without reconstructing the orbit

The argument uses the [published tidal escape test](../docs/Escape.md) and its potential cancellation. We first give the general estimate for arbitrary positive masses. Write $`a=Gm_A`$, $`\Gamma=G(m_A+m_B+m_C)`$, $`\alpha=m_B/(m_B+m_C)`$ and $`\beta=1-\alpha`$. Put $`R=\lVert y\rVert`$, $`r=\lVert x\rVert`$ and $`E=\lVert\dot x\rVert^2/2-\mu/r`$. Choose a length $`L>0`$, a weight $`w\ge\max(\alpha,\beta)`$ and positive speed and spin reserves $`v,j`$. Set

$$
\begin{aligned}
d&=R-wL,\\
W&=2a\sqrt{\mu L/2},\\
P(b)&=\frac{b}{2vd(T)^2}.
\end{aligned}
$$

At an ordinary snapshot $`T`$ of a maximal motion, [check](../ThreeBody/SpatialTidalBounds.lean#L63) $`d>0`$, $`\dot R>0`$, $`\dot R^2\ge v^2+2\Gamma/d`$, $`E+P(W)<-\mu/L`$ and $`\lVert J\rVert\ge j+P(3aL^2/2)`$. Then the solution extends to all future times, $`d'\ge v`$, $`0<r<L`$, $`\lVert J\rVert\ge j`$ and $`E\le-\mu/L`$. In particular $`\int_T^t b\,d(u)^{-3}\,du\le P(b)`$ for $`b\ge0`$. The launch test has no uniform eccentricity cutoff.

### 1. Enclose the frequency

Write $`r_+=\lVert y+\beta x\rVert`$ and $`r_-=\lVert y-\alpha x\rVert`$ for the two outer distances. Use the corrected energy

$$
\begin{aligned}
D_+&=\frac{1/r_+-1/R}{\beta},\\
D_-&=\frac{1/r_--1/R}{\alpha},\\
H&=E-a(D_++D_-).
\end{aligned}
$$

Choose $`U\ge\max(v,\lVert\dot y(T)\rVert+\Gamma/(v d(T)))`$ and $`B\ge UaL^2/v`$. Taylor expansion along the two mass offsets cancels the linear terms. The absolute correction is at most $`a L^2/d^3`$ and the norm of the derivative of $`D_++D_-`$ with respect to $`y`$ is at most $`3L^2/d^4`$. The terms in $`\dot x`$ cancel from $`\dot H`$ by the relative equation. The exterior speed is at most $`U`$ by integrating its acceleration bound $`\Gamma/d^2`$. Consequently $`|\dot H|\le 3vB/d^4`$. Integrate using $`d'\ge v`$, and use the remaining $`B/d(t)^3`$ to return to the uncorrected energy. This gives the [cubic energy bound](Ephem/Energy.lean)

$$
|E(t)-H(T)|\le B/d(T)^3.
$$

Put $`\lambda=\sqrt{-2E}`$. Select $`l,h,A,n,\gamma`$ so that the resulting interval for $`\lambda^2`$ is contained in $`[l,h]`$, $`h\le A^2`$, $`A\ge0`$ and $`|\lambda^3/\mu-n|\le\gamma`$ on this interval. The proof checks this by [polynomial inequalities](Ephem/Rates.lean).

### 2. Follow the angle through every turn

Define $`S=\lambda\, x\cdot\dot x/\mu`$, $`C=1-\lambda^2r/\mu`$. Then $`S^2+C^2=1-\lambda^2\lVert J\rVert^2/\mu^2<1`$. Set $`(p,q)=(S(T),C(T))`$. With $`u(T)=0`$ and $`\dot u=\lambda/r`$ the unforced rotation is

$$
\begin{aligned}
s(u)&=p\cos u+q\sin u,\\
c(u)&=q\cos u-p\sin u.
\end{aligned}
$$

The perturbed equations have $`\dot S=\dot u C+f_S,\ \dot C=-\dot u S+f_C`$. Specifically $`f_S=-S\dot E/\lambda^2+(\lambda/\mu)x\cdot F`$ and $`f_C=2r\dot E/\mu`$, where $`F=\ddot x+\mu x/r^3`$. Use $`\lVert F\rVert\le 2ar/d^3`$, $`|\dot E|\le W/d^3`$, $`|S|\le1`$ and $`\lambda^2\ge2\mu/L`$. The [two errors](Ephem/Drift.lean) are bounded in absolute value by $`b_S/d^3`$ and $`b_C/d^3`$ for

$$
\begin{aligned}
b_S&=\frac{WL}{2\mu}+\frac{2aAL^2}{\mu},\\
b_C&=\frac{2LW}{\mu}.
\end{aligned}
$$

Rotate back through the integrated angle. The [forward comparison](Ephem/Transport.lean) bounds both $`|S(t)-s(u(t))|`$ and $`|C(t)-c(u(t))|`$ by $`P(b_S+b_C)`$. Also $`(u-S)'=\lambda^3/\mu-f_S`$. Put $`M(u)=u-s(u)+p`$ and $`D(u)=1-c(u)`$. Define the deviations $`m=M(u)-n(t-T)`$ and $`d_r=\lambda^2 r(t)/\mu-D(u)`$. For **one common angle** $`u`$ the bounds are

$$
\begin{aligned}
|m|&\le \gamma(t-T)+P(2b_S+b_C),\\
|d_r|&\le P(b_S+b_C).
\end{aligned}
$$

[Settings.observe](Ephem/Estimate.lean) is the resulting theorem. The error allowance for the mean grows linearly from any fixed restart. This gives useful tests over a finite range of dates.

### 3. Invert one increasing function

We have $`M'=D>0`$. Bracket the possible mean between the values at two trial angles and bound $`D`$ between those angles. Alternatively use any trial angle and its residual. Since $`D'=s`$ and $`s^2\le2D`$,

$$
|(D^{3/2})'|\le (3/\sqrt 2) D.
$$

Integrating and using $`|a-b|^{3/2}\le|a^{3/2}-b^{3/2}|`$ for nonnegative $`a,b`$ gives the [uniform estimate](Ephem/Holder.lean)

$$
|D(u)-D(z)|^3\le \tfrac92|M(u)-M(z)|^2.
$$

This bound remains finite as the eccentricity approaches one. A [local bracket](Ephem/Local.lean) is tighter near a turning point.

### 4. Substitute the certified data

With $`T=72`$, $`(L,w,v,j)=(9/8,5/9,43/20,1/4)`$, the [observed snapshot](Ephem/Sample.lean) gives $`d>32.6`$, $`E\approx-8.144870`$, $`H\approx-8.144842`$. We can take $`U=2.5`$, $`B=4.416`$. For $`72\le t\le1001`$ the [calibration](Ephem/Instrument.lean) uses $`n=7.305105`$, $`\gamma=0.000174`$ and gives

$$
\begin{gathered}
16.289425 \le \lambda^2\le16.289941,\\
|m|\le0.165,\\
|d_r|\le0.0017.
\end{gathered}
$$

At 1,000, subtract $`2\pi\cdot1079`$ and use [the bracket](Ephem/Middle.lean) $`[-0.43,-0.16]`$. The other two [tests](Ephem/Forecast.lean) center the bracket near the opposite stationary values of $`D`$. Choosing the integer 1,079 merely reduces the angle. The date proof does not use a count of turns. [Counting every turn](Burrau.md) requires an additional crossing argument.
