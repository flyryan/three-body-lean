# Counting every turn of Burrau’s surviving pair

[Forecasts](README.md) · [Three dates](Estimate.md#three-dates-in-each-direction) · [36–77–85](Second.md) · [Checks](Checks.md)

How often do masses 4 and 5 reach their closest and farthest separations between times 72 and 1,000? A single certified state at time 72, together with bounds for all later times, gives the complete list without integrating the later orbit step by step. The same method applies in the past.

**There are exactly 1,079 local maxima and 1,079 local minima on each side.** They alternate, beginning with a maximum as we move away from the release. The result counts extrema of the actual Newtonian distance. Each maximum lies in $`(1.0976,1.0999)`$ and each minimum in $`(0.00519,0.00730)`$. Every stationary time is one of these extrema. At the two time limits we use local extrema on the full real line, so merely cutting off the observation at 72 or 1,000 never creates an extra turn.

## Initial conditions and forecast

Take gravity 1, masses 3, 4, 5, positions $`(1,3,0),(-2,-1,0),(1,-1,0)`$ and velocities zero. Allow each of the 18 real coordinates to vary independently by at most $`2^{-1200}`$. For either sign $`\sigma\in\{1,-1\}`$, use the elapsed time $`t\in[72,1000]`$ and the separation $`r(t)=\lVert C(\sigma t)-B(\sigma t)\rVert`$. The physical solution exists uniquely for all time, and all pair distances are at least $`1/2500`$.

Number the turns in increasing elapsed time starting at $`i=0`$. For every $`0\le i<2158`$, set

$$
\begin{aligned}
u_i&=\frac{\pi}{3}-0.0941+i\pi,\\
t_i&=72+\frac{u_i+0.8060134}{7.305105}.
\end{aligned}
$$

The actual turn is less than 0.024 time units from $`t_i`$. Even indices are maxima and odd indices are minima. [Drive.spatial and Drive.rest](DriveResult.lean) give the two closed statements. [Report](Drive/Count.lean) and [Table](Drive/Table.lean) specify the counts, strict bounds, ordering and time accuracy.

This question extends the [single-date calculation](Estimate.md), which explains the starting enclosure, the connection with Stefan Ernst’s [TB-51](https://github.com/stefan-ernst/three-body/blob/5358a6f57ece08c393aeb282a3efa200ffa5bb39/PRIOR_WORK.md#L8081-L8122) and why the published launch conditions there exclude this flight. The proof here uses the nonzero sign of the derivative at every possible crossing to control how many extrema the actual orbit has. A bound on the distance at isolated dates would not establish a count.

## Why this finds every turn

### 1. Divide the interval

Put $`n=7.305105`$, $`b_0=72`$ and $`b_i=t_i-\pi/(2n)`$ for $`i>0`$. The [grid](Drive/Grid.lean) ends at $`1000<b_{2158}<1001`$. On the interval $`[b_i,b_{i+1}]`$, let $`x=n(t-t_i)`$. Then $`|x|\le1.8`$, with $`x\le-\pi/2`$ at the left edge and $`x=\pi/2`$ at the right. The first interval needs the wider left allowance.

### 2. Use the actual binary state

Write $`X=C-B`$ in elapsed time, $`\lambda=\sqrt{18/r-\lVert\dot X\rVert^2}`$, $`s=\lambda \langle X,\dot X\rangle/9`$ and $`c=1-r\lambda^2/9`$. Here $`s`$ is proportional to the radial speed of the moving pair. The [clock estimates](Drive/Clock.lean) give $`16.289425\le\lambda^2\le16.289941`$ throughout. The derivative of the distance is $`9s/(r\lambda)`$. With $`\epsilon=(-1)^i`$, the [phase comparison](Drive/Tag.lean) supplies an angle difference $`d`$ at each instant satisfying

$$
\begin{aligned}
|d-s-x|&\le0.167,\\
|\epsilon s+0.9887\sin d|&\le0.0018,\\
|\epsilon c+0.9887\cos d|&\le0.0018.
\end{aligned}
$$

The comparison controls the phase from time 72 directly. It makes no assumption about any earlier zero of $`s`$.

### 3. Locate the zeros

At a zero, $`|d|\le2`$ and $`|\sin d|\le0.0019`$. The inequality $`|d-\sin d|\le |d|^3/6`$ now implies $`|d|\le0.006`$. Thus $`|x|\le0.173`$, and $`-0.9906\le\epsilon c\le-0.9868`$. This gives the timing and separation bounds above, using $`r=9(1-c)/\lambda^2`$. At the left and right edges we instead have $`|s|\le1`$, which puts $`d`$ within 1.4 of $`-\pi/2`$ and $`\pi/2`$, respectively. Hence $`\epsilon s`$ is positive on the left and negative on the right. See the [root estimates](Drive/Root.lean).

### 4. Exclude recrossings

The physical differential equation gives $`s'=\omega c+\delta`$, where $`\omega=\lambda/r\ge3`$ and $`|\delta|\le0.001`$. At any possible zero the derivative of $`\epsilon s`$ is therefore strictly negative. The [crossing lemma](Drive/Cross.lean) gives a unique zero in each interval. Otherwise the function, which is negative immediately after its first downward crossing, would have to return to zero from below. The [signs](Drive/Stable.lean) give strict monotonicity on either side of the turn. The distance increases then decreases at each maximum, with the opposite behavior at each minimum. The timing estimate puts every one of these zeros strictly between 72 and 1,000, including the one in the last interval. The [enumeration](Drive/Rows.lean) counts each once.

### 5. Check both directions

The [physical application](Drive/Flight.lean) uses the two endpoint proofs for the original and the velocity-reversed initial data. Both starts are in the allowed box. For general perturbed velocities the forward and backward lists need not coincide.

See the [single-state angle estimate](Estimate.md#estimating-the-oscillation-without-reconstructing-the-orbit) for the inputs used here. The [verification guide](Checks.md) includes a separate numerical integration that looks for every predicted turn.
