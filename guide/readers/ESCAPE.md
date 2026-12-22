<a name="how-far-apart-will-the-remaining-pair-be"></a>

# Collision-free escape and late binary phases

[Overview](../START-HERE.md) · [Escape paper](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/papers/reading/Escape.pdf) · [Verification of both forecasts](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/forecasts/README.md#reproduction)

In Burrau’s release the distance between masses 4 and 5 has the following certified bounds.

| Time from release | Proved separation |
| --- | --- |
| 999.8682 | Below 0.284 |
| 1,000 | Between 0.647 and 0.803 |
| 1,000.2983 | Between 1.095 and 1.102 |

Escape follows from bounds on energy transfer and torque. Predicting a separation at a specified time also requires control of the accumulated phase error.

<a name="will-the-pair-stay-together"></a>

## Two right triangles

Let $`G=1`$. Release a right triangle from rest with each mass equal to the length of its opposite side. The two triples considered here are 3, 4, 5 and 36, 77, 85.

In both cases the motion exists uniquely for all real time. **The lightest mass escapes in both time directions and the other two remain bound.** The finite trajectory certificates reach times 72 and 67, respectively. The last column bounds every pair distance from below for all time.

| Masses | Steps | Gap bound |
| --- | --- | --- |
| 3, 4, 5 | 3,896 | 1/2500 |
| 36, 77, 85 | 410 | 1/1000 |

Lean verifies enclosures over entire steps. From the last enclosure a differential inequality bounds the remaining gravitational perturbation on the entire future ray.

Lemma 6 of the September report permits an inner collision. A bound on the angular momentum lost by the pair excludes this possibility when the initial angular momentum exceeds the bound.

* **3–4–5.** [Exact plane theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/BurrauKernel.lean#L163) · [Spatial theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/BurrauKernel.lean#L124) · [Build all 82 blocks](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Kernel.md#reproduction)
* **36–77–85.** [Exact and spatial theorems](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/RightTriangle.lean#L15-L27) · [Run the shorter check](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/RightTriangle.md#reproduction)
* **Arbitrary positive masses.** [Energy and angular momentum](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Escape.md#the-test-using-the-pairs-energy) · [Comparison with Lemma 6](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Escape.md#comparison-with-lemma-6) · [Theorem](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/ThreeBody/SpatialTidalEscape.lean#L90) · [Verification](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Verification.md#run-from-source)

## A sufficient test at an ordinary instant

Let body A of mass $`a`$ recede from the centre of mass of B and C, of masses $`b,c`$. Write $`\rho`$ for that outer distance, $`x=q_C-q_B`$, $`r=\|x\|`$, $`\kappa=G(b+c)`$ and $`\Gamma=G(a+b+c)`$. Set $`e=\|\dot x\|^2/2-\kappa/r`$ and $`J=\|x\times\dot x\|`$.

Choose $`L,v,j>0`$, $`w\ge\max(b,c)/(b+c)`$ and set $`d=\rho-wL`$. Assume $`d>0`$, $`\dot\rho>0`$ and

```math
\begin{aligned}
v^2&\le\dot\rho^2-2\Gamma/d,\\
e+\frac{Ga\sqrt{\kappa L/2}}{v d^2}&<-\frac{\kappa}{L},\\
J&\ge j+\frac{3GaL^2}{4v d^2}.
\end{aligned}
```

Then $`\dot\rho>v`$ and $`j^2/(2\kappa)<r<L`$ throughout the future. While the bounds hold, the torque per unit reduced mass is at most $`3GaL^2/(2(d+vt)^3)`$ at elapsed time $`t`$. Integrating gives the last loss term. The energy estimate uses $`r^2\|\dot x\|^2\le\kappa L/2`$ while $`e\le-\kappa/L`$. The strict bounds preclude a first exit.

<a name="where-are-they-in-the-cycle"></a>

## Phase and counts of extrema

Small changes in the binary period accumulate over many revolutions. Subtracting the leading tidal contribution to the energy gives a sharper bound on the phase rate. An increasing angular variable locates the extrema of separation. The sign of each possible crossing excludes uncounted turns.

**Burrau.** Refining the final eight trajectory steps gives the state enclosure at 72. From 72 to 1000 the pair distance has exactly 1079 local minima and 1079 local maxima, each within 0.024 of its predicted time. The opening table gives the separate three-date estimate.

[Derivation](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/forecasts/Estimate.md#three-dates-in-each-direction) · [Dates in Lean](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/forecasts/EphemResult.lean#L29) · [Counting argument](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/forecasts/Burrau.md#why-this-finds-every-turn) · [Count in Lean](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/forecasts/DriveResult.lean#L30) · [Reproduce](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/forecasts/README.md#reproduction)

**36–77–85.** The pair separation exceeds 12.32 at 98.15 and is below 5.1 at 102.11. Between times 67 and 200 it has precisely 17 minima and 16 maxima, each within 1.21 of its predicted time.

[Six dates and the argument](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/forecasts/Second.md) · [Dates and turns in Lean](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/forecasts/BravoResult.lean#L14) · [Reproduce](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/forecasts/README.md#reproduction)

The estimates apply separately in either time direction and permit independent perturbations in all 18 initial coordinates, including out-of-plane components. The radii are 2⁻¹²⁰⁰ for Burrau and 2⁻¹⁵² for the second triangle. Time reversal changes the signs of the perturbed velocities, so the two lists of extrema can differ. The time errors apply only on the stated intervals.

<a name="how-does-stefan-ernsts-idea-enter"></a>

## Stefan Ernst’s estimate

Stefan Ernst’s [TB-51](https://github.com/stefan-ernst/three-body/blob/5358a6f57ece08c393aeb282a3efa200ffa5bb39/PRIOR_WORK.md#L8081-L8122) uses one late state and a single phase equation to estimate a separation at a later date. His [worked example](https://github.com/stefan-ernst/three-body/blob/5358a6f57ece08c393aeb282a3efa200ffa5bb39/foundation/SurvivorExample.lean#L71-L74) illustrates the method.

The [eccentricity bound](https://github.com/stefan-ernst/three-body/blob/5358a6f57ece08c393aeb282a3efa200ffa5bb39/foundation/Survivor.lean#L17-L22) requires squared eccentricity at most 9/16. From the two certified dates onward it is at least 1751/1800 and 104129/104976, respectively.

No earlier observation can satisfy the full test either. Let $`V`$ be A’s velocity relative to the centre of mass of B and C. The [other launch conditions](https://github.com/stefan-ernst/three-body/blob/5358a6f57ece08c393aeb282a3efa200ffa5bb39/foundation/TidalBudget.lean#L19-L25) would ensure $`J\|V\|/\kappa\ge1/8`$ forever. Here the limsup is at most $`7/60<1/8`$, independent of units.

The forecasts use the same strategy with different estimates and independently written code.

[Compare the inequalities](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/forecasts/Estimate.md#direct-test) · [Both exclusions in Lean](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/forecasts/EphemCases.lean#L26-L41) · [Reproduce](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/forecasts/README.md#reproduction)

**Verification.** Lean checks the numerical enclosures for both exact releases and the two spatial neighbourhoods above. The [larger Burrau box of radius 2⁻⁵⁵](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/docs/Early.md) relies on an external trajectory bound. The [forecast checks](https://github.com/flyryan/three-body-lean/blob/2d497629f975f00c8a0c965fe636f298ef39c1bf/forecasts/Checks.md) identify the independent numerical tests. These computations address the stated triangles.
