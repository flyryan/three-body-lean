# The 36–77–85 flight from one state at time 67

[Forecasts](README.md) · [3–4–5](Burrau.md) · [Angle estimate](Estimate.md) · [Checks](Checks.md)

Going forward or backward from release, the two heavier bodies pass through **17 local minima and 16 local maxima** of their distance between elapsed times 67 and 200. We can bound all 33 dates to within 1.21 time units and separate far and near phases at specified dates. The proof uses a single state at time 67, measured in the direction of travel.

## What the observer can infer

Take gravity one and masses 36, 77, 85 in the order A, B, C. Place them at

$$
\begin{aligned}
A&=(-85/2,0,0),\\
B&=(85/2,0,0),\\
C&=(4633/170,2772/85,0)
\end{aligned}
$$

with zero velocities. The initial separation BC is 36, AC is 77 and AB is 85. Each of the eighteen real coordinates of the positions and velocities may change independently by at most $`2^{-152}`$. The unique maximal motion exists on the whole real line with every distance at least $`1/1000`$. For each choice of $`\sigma=\pm1`$, put $`r(t)=\lVert C(\sigma t)-B(\sigma t)\rVert`$. The lists for the two signs need not coincide for perturbed data.

At every elapsed time $`t\ge67`$, $`1/324<r(t)<12.96`$. The six additional bounds are strict.

| Elapsed time | Separation |
|---:|---|
| 98.15 | Above 12.32 |
| 100 | Above 9.4 |
| 102.11 | Below 5.1 |
| 193.34 | Above 11.69 |
| 197.30 | Below 8.7 |
| 200 | Above 9 |

Set $`n=0.7921`$. For $`i=0,\ldots,32`$ in order, the turn lies within 1.21 of

$$
\begin{aligned}
u_i&=(i+1)\pi-0.231326,\\
t_i&=67+\frac{u_i-0.22884}{n}.
\end{aligned}
$$

Even indices are minima, all in $`(1/324,0.295)`$. Odd indices are maxima, all in $`(12.37,12.96)`$. Every zero of the derivative on the closed time interval is included. Neither endpoint is stationary. Local extrema here refer to the whole time axis.

The closed statements are [Bravo.spatial and Bravo.rest](BravoResult.lean). [Dates](Bravo/Windows.lean), [Table](Bravo/Table.lean), [Report](Bravo/Rows.lean) and [Program](Bravo/Prediction.lean) specify their conclusions.

## Why the dates can be certified

Stefan Ernst's [TB-51](https://github.com/stefan-ernst/three-body/blob/5358a6f57ece08c393aeb282a3efa200ffa5bb39/PRIOR_WORK.md#L8081-L8122) motivates a finite-date prediction from a single escape snapshot. The [launch test and comparison](Estimate.md#direct-test) show why the original restrictions exclude both triangles even after changing the units. The development here uses the [energy correction and angle estimate](Estimate.md#estimating-the-oscillation-without-reconstructing-the-orbit), without importing a third-party proof or evaluator. The [earlier calculation for 3–4–5](Burrau.md) has a different start time, accuracy and horizon.

At 67, the [public trajectory proof](../RightTriangle.lean) supplies enclosures of all three positions and velocities with errors of at most $`10^{-4}`$ per Euclidean body vector. Use $`x=C-B`$, $`y=A-(77B+85C)/162`$ and $`\mu=162`$. With $`L=12.96`$ the clearance $`d=\lVert y\rVert-(85/162)L`$ is at least 50.9, the outer radial velocity is at least 4.94 and the relative angular momentum norm is at least 1.8. These satisfy the tidal test with outward speed 4 and angular momentum reserve 1. The corrected specific energy lies in $`[-12.721,-12.7197]`$. The cost $`9070/50.9^3`$ bounds its conversion to the time-dependent specific energy $`E`$. Hence for $`\lambda=\sqrt{-2E}`$,

$$
\begin{gathered}
25.30\le\lambda^2\le25.58,\\
\left|\lambda^3/\mu-n\right|\le0.0066.
\end{gathered}
$$

Write $`S=\lambda\,x\cdot\dot x/\mu`$ and $`C_0=1-\lambda^2r/\mu`$. Their initial values $`p,q`$ lie in $`[-0.22894,-0.22874]`$ and $`[-0.97168,-0.97144]`$. With $`\theta(67)=0`$ and $`\dot\theta=\lambda/r`$, each component of the rotated initial pair

$$
\begin{aligned}
s(\theta)&=p\cos\theta+q\sin\theta,\\
c(\theta)&=q\cos\theta-p\sin\theta
\end{aligned}
$$

tracks its counterpart within 0.041. Write $`\tau=t-67`$. Integrating $`(\theta-S)'`$ directly gives

$$
|\theta-S+p-n\tau|\le 0.0066\tau+0.023.
$$

The six observations follow by bounding this angle modulo full rotations and using $`r=\mu(1-C_0)/\lambda^2`$. Uncertainty in the frequency grows into timing uncertainty. At 197.30 the proof allows a much larger separation than the numerical trial finds. This matters because the actual minimum is very brief.

## Why the count is exact

Partition $`[67,200]`$ at midpoints between consecutive predicted dates. In cell $`i`$ use $`u_i`$ from the timing formula and put $`z=n(t-t_i)`$, $`\delta=\theta-u_i`$ and $`\epsilon=(-1)^{i+1}`$. The component estimates give

$$
\begin{aligned}
|\epsilon S+0.998\sin\delta|&\le0.042,\\
|\epsilon C_0+0.998\cos\delta|&\le0.042.
\end{aligned}
$$

The direct angle estimate bounds $`|\delta-S-z|`$ by $`0.0066\tau+0.024\le0.905`$. The affine bounds on $`z`$ and on the error show $`|\delta-S|\le3.045`$ even in the two end cells. Using the worst timing error from the last cell in the first one would lose this property.

At a zero of $`S`$ one has $`|\sin\delta|<0.043`$ and $`|\delta|\le3.045`$, so $`|\delta|<0.05`$. This yields $`|z|<0.955`$, $`\epsilon C_0<-0.954`$ and all the stated time and size bounds. Moreover $`(\epsilon S)'<0`$ there since $`\dot\theta\ge0.38`$ and the additive error is at most 0.004.

At a right cell endpoint $`z\ge1.57`$, hence $`0.665\le\delta-S\le3.045`$. The bound $`|S|\le|\sin\delta|+0.042`$ excludes both $`\delta\le0`$ and $`\delta\ge\pi`$. If $`\epsilon S\ge0`$ then $`|S|\le0.042`$, forcing $`0.05\le\delta\le\pi-0.05`$ and contradicting the sine estimate. The sign is therefore negative. Negation gives the positive sign on the left. Continuity gives a zero, and two downward crossings would require another zero with a different crossing direction. Thus every cell contains exactly one turn. The sign of $`S`$ is the sign of the distance derivative. This proves the count and rules out any stationary endpoint, including the cutoff at 200.

[Rebuild the proof](README.md#reproduction) · [Compare with the independent arithmetic and orbit checks](Checks.md)
