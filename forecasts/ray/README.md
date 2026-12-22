# All turns after time 72 in Burrau's triangle

The same [time-72 data](../Estimate.md#which-information-from-the-first-72-units-is-needed)
give **10,251 strict maxima and 10,251 strict minima** of the distance
between masses 4 and 5 from time 72 to 8,889. These exhaust the
stationary points. The count holds separately on the negative side,
and for every initial position and velocity coordinate perturbed by
at most $2^{-1200}$. The [original report](../Burrau.md) through time
1,000 and its date-specific bounds hold on the same motion.

The index has **no final row**. On either time direction, write
$t_i$ for the absolute time of turn $i$, starting with $i=0$ after 72.
Even rows are maxima in $(1.0976,1.0999)$, odd rows minima in
$(0.00519,0.00730)$. One number $\nu$ for the entire sequence satisfies

```math
|\nu-7.305105|\le 0.000174,\qquad
\left|\nu(t_i-72)-(\pi/3-0.0941+i\pi+0.8060134)\right|\le 0.016.
```

The unknown frequency is shared across rows. In fact **two consecutive
runs of any equal number of half-turns agree in duration with a decaying
error** that does not involve the frequency:

```math
|(t_{i+2k}-t_{i+k})-(t_{i+k}-t_i)| \le \frac{2}{(32.6+0.9i)^2}.
```

For a single requested index, subtract 0.016 from the target phase
and divide by 7.305279 for a lower elapsed time; add 0.016 and divide
by 7.304931 for an upper one. These intervals widen with the index.
No measurement of the limiting orbit is needed. Neither the one-row
accuracy nor exact counts at arbitrary cut dates are uniform.

## Proof

1. [RayEnergy](RayEnergy.lean): for general `Ephem.Settings` write
   $d$ for the protected gap, $J$ for the cubic energy allowance
   coefficient, $A$ for the upper bound on the energy root, and
   $\mu=G(m_B+m_C)$. Integrating the corrected-energy derivative
   **between later dates** $s\le t$ costs
   $J(d(s)^{-3}-d(t)^{-3})$. The same launch speed bound applies
   throughout. Returning to the specific energy at both ends gives
   $|E(t)-E(s)|\le 2J/d(s)^3$. Compare the cubes of the positive
   energy roots using $|x^3-y^3|\le 2A|x^2-y^2|$. Pass to the
   [known limit](../../ThreeBody/SpatialKeplerFrequency.lean) to get
   $|n(s)-\nu|\le 8AJ/(\mu d(s)^3)$ at **every** date from handoff.
2. [RayPhase](RayPhase.lean): integrate this tail once, using
   $d'\ge v$. The joint mean error is at most
   $(8AJ/\mu+2b_S+b_C)/(2v d(T)^2)$ in the
   [notation of the estimate](../Estimate.md#2-follow-the-angle-through-every-turn).
   `Settings.joint` gives `Readout` at all future dates with one
   frequency, so the existing radius test applies. The generic bound
   has no eccentricity denominator.
3. [RayGrid](RayGrid.lean) and [RayCross](RayCross.lean): at the
   3–4–5 handoff the mean allowance is at most 0.007 and the two
   rotating-coordinate allowances at most 0.0017. Scale the grid
   about 72 by $7.305105/\nu$. The crossing argument now holds
   on every cell. At a zero, the angular discrepancy is at most
   0.006; the phase comparison costs at most another 0.010.
4. [RayIndex](RayIndex.lean): the cells cover the ray, and the
   derivative signs give exactly one strict extremum per cell.
   `Index.cut` eliminates the slope. At 8,889 even the slowest
   admissible clock has passed row 20,501 and even the fastest
   has yet to reach row 20,502.
5. [RayRuns](RayRuns.lean): integrate the mean and rotating coordinates
   **between** rows $i$ and $i+k$. Both sine components vanish, and
   the first cosine has magnitude at least 0.98. The global tube fixes
   the winding number, so the sine bound controls the angle itself.
   With $d_i=32.6+0.9i$ below the protected gap at the first turn,
   $|\nu(t_{i+k}-t_i)-k\pi|\le 7/d_i^2$. Subtract two such estimates
   and use $\nu>7$ to eliminate the slope.
6. [RayRelease](RayRelease.lean) and [RayResult](RayResult.lean):
   use the published ledgers. Reverse the initial velocity for the
   past. The two slopes need not agree for perturbed launches.

## Reproduction

Run the [forecast verification](../README.md#reproduction), including
both trajectory builds. If building only selected library targets,
include `lake build ThreeBody.NoReturn` for `Drive.Cross`.
From the repository root, pass the `New build`
directory to:

```sh
lake env bash forecasts/ray/check.sh .local/forecast.XXXXXXXX
```

The script builds the extension in a fresh directory with warnings
as errors, checks [the physical statement and axiom dependencies](RayAudit.lean)
and runs `leanchecker --fresh --verbose RayAudit`. It uses the same
`BURRAU_PROOF` and `RIGHT_PROOF` defaults as the forecast package.
