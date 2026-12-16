# Probabilities for one observation

[Subject index](README.md#uncertainty-and-probability) · [Reader’s guide](../Uncertainty.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

<details>
<summary>Definitions and results used below</summary>

* [AA · Predicting positions through close encounters](fast_forecast.md)
* [AT · Work bounds for uncertain starting data](forecast_probability.md)
* [BV · Searching a whole range of initial states](uniform_prediction.md)
* [BW · A forecast for a region of starting data](family_positions.md)
* [CG · Integrating over uncertain inputs](volume.md)

</details>

An uncertain initial state evolves deterministically. For a distribution of errors one may want the chance that a particular distance, position, relative speed or energy lies in a specified range. Here we consider the entire distribution of positions and velocities at a given time. We also consider a distribution constrained to zero angular momentum.

## Statement

Use the compact input bounds of Theorem BV in dimension $`d=2`$ or $`3`$. Take rational masses, gravity and observation time in the stated ranges. In centered orthonormal Jacobi position and velocity coordinates $`X,P`$ use any of the following invariant measures. Write $`\mathcal H=|P|^2/2-U(X)`$ for the energy and $`J`$ for the scalar planar angular momentum.

* Use ordinary phase volume $`dX\,dP`$ or the energy measure $`\delta(\mathcal H-e)\,dX\,dP`$ for a specified rational $`e`$.
* In the plane one may insert $`\delta(J)`$ in either measure.

One can take specified rational center data or include both center variables with Lebesgue measure. One can include the masses, gravity, center data and observation time as conserved parameters, each fixed or integrated over its own bounded range. More precisely a component integrated as a parameter has Lebesgue measure in that parameter. For the center use its data at time zero with the known drift added at observation. Take a nonnegative **rational semialgebraic** weight, with positive finite integral, supported on the given initial domain. Correlations are arbitrary. Normalize by the integral. Rational here concerns the formulas, as in CG. This includes uniform volume in any ordinary region given by rational polynomial inequalities of positive volume.

**Proposed theorem CH.** In deterministic bit time polynomial in $`L+n`$ one can do each of the following.

1. Compute to absolute error $`2^{-n}`$ the probability of **any rational semialgebraic event at observation**, including tests of the positions and velocities together. $`L`$ includes the input and event lengths and polynomial degrees, under the convention of Theorem CG.
2. Construct one distribution of polynomial description length within total variation distance $`2^{-n}`$ of the true observed law. Event probabilities under this distribution can in turn be evaluated to any absolute precision by Theorem CG. Its construction is independent of the event.
3. Compute probabilities for $`M_H`$ and $`d_H`$ in the sense of a sample with uniformly bounded additive error $`2^{-n}`$ in those variables. More precisely, their approximants of BV can be included in an evaluation of a semialgebraic event against the approximating distribution in part 2. One has a joint coupling with the actual scalar values at that tolerance, with arbitrarily small exceptional probability at the same polynomial cost in the requested bit precisions. A possible atom at a specified scalar threshold need not be resolved.

For part 3 the coupling concerns the two scalar outputs. In the same coupling one can have arbitrarily small **coordinate errors** in phase space with arbitrarily small exceptional probability. The total variation assertion in part 2 concerns the marginal law of the observed phase coordinates and parameters. We make no joint total variation assertion for deterministic readouts appended to a continuous vector. For example, shifting an exactly redundant measurement by any nonzero amount can make joint distributions mutually singular.

We use the convention $`\|\nu-\mu\|_{\rm TV}=\sup_S|\nu(S)-\mu(S)|`$ for probabilities. Observation can mean a random time under the input weight. Thus the event calculation also covers a mean fraction of a time interval spent in a region. An event anywhere in the interval, with each input counted at most once, will require separate treatment.

As in BV the polynomial can be extremely large. This is a complexity assertion for fixed compact bounds. It does not assume an angular momentum margin, a minimum separation along the trajectories, or a bound on the number of revolutions or earlier line-ups. Individual initial states selected by atoms in all phase variables are outside the assertion.

## Coordinates for the invariant measures

Here are explicit finite charts that also specify the singular measures. Set $`l=2d`$, $`X=R u`$, $`|u|=1`$. Use a largest absolute component of $`u`$ with a specified sign. Divide the other components by its absolute value, giving parameters in $`[-1,1]^{l-1}`$. Then $`u`$ is a signed unit component and these parameters normalized together. Ties are assigned by the first index. Write $`V(u)=U(u)`$, so $`U(X)=V/R`$. Use as remaining coordinates the velocities and, for a free energy, the energy $`e`$. On $`J=0`$ eliminate one velocity component using $`(\mathcal R u)\cdot P=0`$ where $`\mathcal R`$ rotates both planar Jacobi vectors through a right angle. Use the pivot corresponding to the chosen largest position component. In all cases

```math
                        R=V(u)/(|P|^2/2-e).                    \tag{CH1}
```

Use only a positive denominator and ordinary shapes. The invariant measure has density $`w`$ in the chart equal to the surface Jacobian of $`u`$ times $`R^{l+1}/V`$, with an extra factor $`1/(R|(\mathcal R u)_{\rm pivot}|)`$ in the spin-restricted case. This follows from polar integration and the derivative $`V/R^2`$ in the radial direction, eliminating the spin component first. The eliminated velocity depends on shape and the remaining velocities, independently of radius. The formulas are nonsingular even at zero speed. All functions in this change of variables are rational semialgebraic with fixed degrees. The normalizing constant of a probability need not be algebraic.

On the initial compact sets all Jacobians have positive uniform bounds above and below, as do the relevant denominators. Use CG in these coordinates to normalize, and to cut the raw weight at a dyadic bound if necessary, losing probability at most $`2^{-n-8}`$. One may then renormalize the clipped weight. Indeed the positive mass is at least $`2^{-\mathrm{poly}(L)}`$ and the cutoff under its graph for the required absolute tolerance has polynomial bit length by (CG4). In what follows take a bound $`2^B`$ of polynomial bit length for the raw clipped weight, its normalizing factor and their product, increasing $`B`$ as needed. Fixed volume factors for parameter intervals are harmless. We use a zero extension off the initial support.

## Exceptional sets

Put $`p\ge1`$. Outside probability at most $`C2^B 2^{-p}`$ one has $`M_H\ge2^{-p}`$, by (AT2) since the smallest flux exponent is one. Apply it on each specified energy level and integrate over a bounded energy range when free. Equivalently use the stopped-flow measure estimate in the proof of AT, before normalizing a slice. The rescaling by $`\kappa`$ in AT has bounded factors here. The same argument proves that almost every initial state has ordinary motion for the whole time, in both directions. The invariant measure is preserved by the flow up to null sets.

We will also need a pair estimate, **including the planar zero-spin level**. On runs with $`M_H\ge2^{-p}`$, positions, radial momentum and all exterior Jacobi velocities for a uniquely very close pair are bounded by $`2^{C(1+p)}`$ by (AA2) and its proof. Let $`r=2^{-b}`$ with $`b\ge C_0(1+p)`$ sufficiently large. At a fixed time the invariant measure of the relevant states with a specified gap in $`[r,2r]`$ is at most

```math
                       2^{C(1+p)} r^{1+d/2}.                   \tag{CH2}
```

To see this use mass Jacobi coordinates for this pair. Its position contributes $`O(r^d)`$, and the outer position has size between $`2^{-C(1+p)}`$ and $`2^{C(1+p)}`$. Keep the outer velocity within the bound just obtained. The pair speed is comparable to $`r^{-1/2}`$ by energy. For unrestricted velocities, integrate the inner energy delta in speed, giving a factor at most $`C r^{1-d/2}`$. In the constrained plane eliminate the transverse outer velocity by $`J=0`$ at cost at most $`2^{C(1+p)}`$. In the energy the remaining inner kinetic form is positive quadratic, with the extra square from the eliminated velocity of size at most $`C 2^{C(1+p)} r^2`$ times the original square. Radial integration gives the same bound. All remaining intervals and angular factors cost at most $`2^{C(1+p)}`$. This proves (CH2).

At the first touch of $`r`$ the preceding traversal from $`2r`$ takes at least $`c r^{3/2}`$ because the pair speed is at most $`C r^{-1/2}`$ in that annulus. The initial gap is larger than $`2r`$. Integrate (CH2) over time and use invariance. The probability of **any** pair falling below $`r`$ while the radius floor holds is at most

```math
                   2^{B+C(1+p)}r^{(d-1)/2}.                    \tag{CH3}
```

Choose $`p`$ a sufficiently large multiple of $`1+n+B`$ and $`b`$ a sufficiently large multiple of $`1+p+n+B`$. In what follows the good trajectories obey both floors and each exceptional probability is at most $`2^{-n-8}`$. Increasing these multiples gives any further fixed allocation of the error.

On the good set the phase coordinates, chart parameters, weights $`w`$ and their reciprocals where applicable, and first derivatives of the coordinate transformations and $`w`$ are bounded by $`2^{C(1+b)}`$. Indeed use (AA2), energy and (CH1). The denominators are bounded away from zero by $`2^{-C(1+b)}`$ and the defining inequalities have this much room, apart from chart seams. These bounds hold with enlarged constants on neighborhoods of radius $`2^{-C'(1+b)}`$ in a continued chart. In particular a neighborhood of width $`\epsilon`$ of the chart seams, at either end, costs at most $`2^{B+C(1+b)}\epsilon`$ in probability on the good set, by invariance and ordinary coordinate volume. This includes the boundary faces of the shape cubes. Fixed, unperturbed parameter variables create no seams.

## Choosing just one integer

We give details on multiplicities in the description of BW. It suffices, for prescribed $`m`$, to output a single approximate state with error $`2^{-m}`$ on the good inputs, with one integer per input. All graph sizes and bit costs will be polynomial in $`m+b+p+L`$. First restrict to the real semialgebraic test $`\widehat M\ge 3\cdot2^{-p}/4`$, using BV to error $`2^{-p}/8`$. For rejected starts use a dummy result with integer zero. On accepted starts the floor $`2^{-p-1}`$ is valid.

Use the two prefix possibilities of BW. One ends at the observation on the bounded pieces, with the time tolerance of BW. The other ends on one of the strict escape overlaps, **before selecting a cycle**, at a time at most $`H`$ plus the same allowance. The overlap tests and estimates of BW suffice for the entire continuation from there. Allow slack between the true cover and the usable charts. Every accepted input has one of these prefixes. Each admissible prefix shadows a true prefix at its prescribed parameters, with errors in its final clock, positions and scaled chart variables as small as $`2^{-q}`$ for $`q`$ any sufficiently large polynomial in $`m+b+p+L`$. This follows from the estimates after (BV3) and (BW2), increasing the internal precision by the stated number of guard places. One can take the time tolerance larger than the construction error and still as small as required.

Select a single prefix, including its continuous data, by real elimination. Here and below one may take the first available list and select successive coordinates in the projected feasible fibers. In a bounded nonempty one-dimensional fiber use the infimum if present and otherwise the midpoint of the first open interval up to its right boundary. Such an interval exists by semialgebraicity. These conditions, including the suprema or infima, have fixed-variable formulas. Iteration through the fixed number of coordinates, eliminating after each step, costs polynomial work. On a bounded final piece read the output with integer zero. At a switch with predicted time greater than or equal to $`H`$ the switch itself suffices, again with integer zero.

Otherwise denote the predicted switching time by $`t_0`$. For integer $`j\ge1`$ use the polynomials of BW to read absolute physical time $`t_j`$ at angle $`2\pi j`$, assigning shared block endpoints to just one block. For the same selected prefix these readings approximate **one true sequence** uniformly to $`2^{-q}`$ with suitable guard places, using the matched true lift and its time. Its successive increments exceed $`2^{-C(1+p)}`$ by (BW2) and the scale at the switch. Choose the last integer $`Q\le2^{C'(1+p)}`$ large enough for $`t_Q>H`$ even with slack. The readings are strictly ordered. Thus imposing

```math
                          t_j\le H < t_{j+1}                      \tag{CH4}
```

selects exactly one nonnegative integer. Use the partial period description for this integer. A time residual of a suitable fixed multiple of $`2^{-q}`$ suffices. Indeed the true time function is continuous, and its two endpoints are within $`2^{-q}`$ of the bracket values. A closest time, including an endpoint, has an admissible approximation. Select a single partial solution by the real rule with $`j`$ treated as a parameter. The construction uses no other integer. In (CH4) the next index is the expression $`j+1`$.

For the readout of velocities, at a gap of at least $`r/2`$ the lift conversions have denominators bounded below by $`2^{-C(1+b)}`$ in the units used, with $`C`$ increased to include the escape scaling. Use these conversions only with such a guard, taking a dummy output at very small computed separations. The position and clock estimates of BW apply before this test. At a good input the final gap is at least $`r`$ and all conversions can be made for sufficiently accurate calculations, using e.g. $`3r/4`$ for the computed-gap test. Over the clock discrepancy the gap stays above $`r/2`$ by the ordinary speed bound in that neighborhood, and the acceleration is $`O(r^{-2})`$. This also applies to an endpoint discrepancy just beyond the horizon. The resulting position and velocity accuracy is as claimed. The approximate vector can be read in a largest-component chart, with a deterministic tie rule, retaining the **original** energy and parameters. Use arbitrary defaults throughout on failures of auxiliary readout tests. On the good inputs away from chart seams the chart label is correct and coordinate errors can likewise be made $`2^{-m}`$ by increasing $`q`$. This proves the graph assertion needed for probability calculations. Taking an arbitrary existential output of BW before summing slices could have counted a single start many times.

## Stability of the reverse observation

We record a local modulus. On any ordinary path of duration at most the time bound with the scales above, perturbing its observed endpoint by at most $`2^{-k}`$ in an invariant chart, with the parameters fixed, changes the initial state of the backward motion by less than $`2^{-h}`$ if

```math
                         k\ge C(1+b+h)^C .                     \tag{CH5}
```

For sufficiently large $`k`$ the perturbed path exists and is ordinary on the entire return. We may require the same position and velocity accuracy at every intermediate time. A version for forward prefixes holds as well.

Here is one proof with explicit attention to the promise in AA. Compare the motions in reversed time from the observation until first loss of half the floors. Up to this time both inputs to AA have $`B`$ of (AA1) bounded by $`C(1+b)`$ and bounded $`\Gamma`$. If they agree to enough places the same oracle responses may be supplied up to the largest required precision. More precisely, two numbers within $`2^{-N-2}`$ admit common valid dyadic answers at precisions through $`N`$, by rounding near their midpoint. The uniform digit bound in AA therefore gives position closeness at every rational intervening time and then by continuity throughout. Initial conversion from a chart costs $`O(1+b)`$ extra places. Take this position tolerance much smaller than the two floors. This precludes the first loss, and ordinary continuation is available. For velocities use a secant on a time interval of length $`2^{-h-C'(1+b)}`$ and the bound $`2^{C'(1+b)}`$ on acceleration, with extra constant digits for slack. Near the starting end of the comparison one may instead use the given velocity perturbation and the same acceleration bound for the first such interval. The argument is uniform down to zero duration. Increasing $`k`$ gives the same conclusion in initial chart coordinates on common charts. This proves (CH5). In particular it is unnecessary to pay an exponential of the maximum force derivative over the entire physical interval.

## Total variation

Regard the invariant parameters, including energy, as held fixed, integrating over any free parameters at the end. In each observed chart let $`g`$ denote the probability density in the remaining coordinates with respect to Lebesgue measure, including the global normalization. Extend by zero to the chart's entire coordinate space. Up to null sets $`g(y)`$ is the initial weight evaluated at the true backward image $`x`$, times the normalization and $`w(y)`$, by invariance. We claim that for any vector $`a`$ of length at most $`\epsilon=2^{-k}`$ in those coordinates,

```math
               \sum_{\rm charts}\int |g(y+a)-g(y)|\le 2^{-n-3}  \tag{CH6}
```

for $`k`$ polynomial in $`n+L`$. The integral includes the parameters. One may increase all earlier exceptional-set precisions by a fixed amount.

Since translations preserve each integral, it suffices to estimate twice the positive part of $`g(y)-g(y+a)`$. Thus the exceptional inputs cost at most twice their mass. On the good part remove the final seam neighborhood of width $`2\epsilon`$ and an initial seam neighborhood of width $`2^{-h+1}`$, for $`h`$ to be chosen. Use (CH5) to associate $`y+a`$ to a point $`x'`$ in the same initial chart within $`2^{-h}`$ of $`x`$ in chart coordinates. Replacing $`w(y+a)`$ by $`w(y)`$ costs at most $`2^{B+C(1+b)}\epsilon`$ on integrating, by the chart bounds and the size of the good image. For the remaining difference change variables back with invariant measure. It remains to compare the clipped initial weight at $`x,x'`$. No bound on its derivative is needed.

In the initial chart put an auxiliary height variable below the graph of the nonnegative clipped weight. The height difference is the integral over heights of the absolute difference of the two membership indicators. If membership changes, the point with coordinates $`x`$ and that height lies within $`2^{-h}`$ of the zero set of a nonzero test polynomial for the subgraph. Include the initial support restrictions, and apply real elimination first. This argument applies in the space including free parameters, with zero displacement in them. The number and degrees of tests are polynomial in $`L+B`$, and the height is at most $`2^B`$. By (CG5), with bounded initial Jacobian and the normalization included, the integrated cost is at most $`2^{C(1+B)}\mathrm{poly}(L+B)2^{-h}`$. Choose $`h`$ a large polynomial in $`n+B+b+L`$, then $`k`$ as in (CH5) or larger. The seam costs satisfy the same requirements. This proves (CH6).

Add independent uniform chart noise in a cube of side $`\epsilon/\sqrt{2l}`$ or a smaller comparable dyadic side, centered at zero. First do so for the exact law. By (CH6) this changes total variation by at most $`2^{-n-3}`$. Then center the cube at the selected approximate answer. Translated equal cubes have total variation distance at most the sum of the component shifts divided by the side length, by their overlap. Choose $`m=k+n+C`$ with sufficient slack. The chart label is unchanged except on the exceptional and seam sets already bounded. These errors together are smaller than $`2^{-n}`$, including clipping. Decode the noisy chart by (CH1), using a common fixed default on invalid coordinates. Applying the same measurable map to both laws cannot increase their distance. For the coupling assertion, share the initial draw except on the clipping loss. On good inputs away from seams the decoding costs at most a $`2^{C(1+b)}`$ factor in error. Increasing $`k`$ gives any prescribed positional and velocity precision in this coupling. Evaluate the BV scalar approximations on the same initial draw.

Finally the approximate measure is specified by the clipped input graph with its chart Jacobian, the selected graph with one integer, the independent noise cube and the decoding rule. A semialgebraic event on this vector is integrated under the input weight with noise, taking its real projection with the integer held free. Exactly one integer is used for any draw. Sum by CG and divide by the positive mass and noise volume. The lower bounds for normalization and the noise scale require only polynomially many extra places. This proves Theorem CH. $`\square`$
