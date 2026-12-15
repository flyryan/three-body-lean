# What changes if some launch velocities are more likely?

[Experiment](Collisions.md#an-example-with-exact-starting-data) · [Uniform sampling](Chance.md) · [Time to first visit](Waiting.md) · [Main theorem](../ThreeBody/SpatialWeightResults.lean#L19) · [Proof index](AuditSampling.md)

**A smooth bias can change the chance of a close approach and leave the waiting-time curve intact.** A stronger bias can make almost every success happen on the very first pass, even if the probability of an exact collision is zero. Lean gives a test that separates these possibilities.

## The experiment

Keep the [same three bodies](Collisions.md) and draw the sideways velocity $`k`$ of C relative to B between −0.01 and 0.01. Fix A’s initial outward speed $`p\ge1`$ or the total energy $`E\ge-2/3`$. Let $`S_R`$ be the set of launches for which the B–C distance falls strictly below $`R`$ at some finite time from launch onward.

A uniform draw gives equal probabilities to intervals of equal length. Now let $`\mu`$ describe how often the experiment picks each part of the velocity interval.

## The common case

Suppose the draw has a [continuous probability density](../ThreeBody/SpatialWeightDensity.lean#L22) $`w`$. Call its value at the limiting launch $`a=w(k_{\ast})`$. Then

```math
\lim_{R\downarrow0}\frac{\mu(S_R)}{R^{1/3}}
=3a\left(\frac cQ\right)^{1/3}.
```

The constants $`c`$ and $`Q`$ are the same [spacing and distance constants](Spacing.md) as in the uniform experiment. The uniform density is 50. A density twice as high at the limiting velocity gives twice the leading probability, even if it is much lower elsewhere. If $`a=0`$ the displayed limit is zero. A different scale may be needed.

For $`a>0`$, focus on the launches that succeed. Their [distribution of first visits](Waiting.md) has the same limit as with a uniform draw. This holds both for physical time and for pass number.

## An exact test for less regular sampling

The proof allows more general distributions. Assume that close to $`k_{\ast}`$ the probability of **every measurable subset** is approximately $`a`$ times its length, with $`a>0`$. [The precise assumption](../ThreeBody/SpatialWeightSampling.lean#L21) bounds the error by any prescribed multiple of the length inside a sufficiently small neighborhood. [A local density continuous at that point is enough](../ThreeBody/SpatialWeightRegular.lean#L24). Farther away, the draw can even put positive probability on individual velocities.

For each fixed pass $`n`$, let $`k_n`$ be the velocity that makes B and C collide on that pass. [The test](../ThreeBody/SpatialWeightCriterion.lean#L40) is

```math
\lim_{r\downarrow0}
\frac{\mu([k_n-r,k_n+r])}{r^{2/3}}=0
\qquad\text{for every fixed } n.
```

The test asks how much probability sits near each isolated collision velocity. There is no requirement that the limits converge at the same rate for all passes. Under the local assumption above, the following are equivalent.

1. The test passes at every $`k_n`$.
2. [The cube-root formula](../ThreeBody/SpatialWeightCriterion.lean#L40) has exactly the coefficient shown above.
3. [Every measurable selection of successful launches](../ThreeBody/SpatialWeightUniform.lean#L50) has asymptotically the same conditional probability as with uniform sampling. This includes selections that change with $`R`$. Mathematically, the two conditional distributions approach each other in total variation.
4. At **one** fixed positive multiple of the [characteristic time](Waiting.md#a-clock-set-by-one-orbit), the fraction seen converges to the predicted value. For example, at three quarters of that time, [the limiting fraction must be one half](../ThreeBody/SpatialWeightTest.lean#L52). A fixed positive multiple of the pass count scale works too.

This last statement requires a limit over shrinking targets. One simulation at one distance cannot establish it.

### Why this is the boundary

A small distance $`R`$ selects a velocity window with radius on the order of $`\sqrt R`$ near an individual collision velocity. The overall probability scale is $`R^{1/3}=(\sqrt R)^{2/3}`$. The test says each fixed window contributes a negligible fraction.

Outside a small neighborhood of the limiting velocity, [only finitely many windows matter](../ThreeBody/SpatialWeightNeighborhood.lean#L27). Inside that neighborhood, the local density controls the error for **all** subsets. Conversely, the launches with a late first visit [concentrate near the limiting velocity](../ThreeBody/SpatialWeightFocus.lean#L30) regardless of the sampling law. Their probability pins down the denominator if even one predicted conditional fraction is correct.

## A counterexample where collisions have probability zero

Flip a fair coin.

* Heads gives the original uniform draw of $`k`$.
* Tails gives a uniform number $`u`$ between 0 and 0.02. Launch at $`k=k_0+u^2`$, where $`k_0`$ gives a collision on the first pass.

[This rule](../ThreeBody/SpatialWeightExample.lean#L21) assigns probability zero to [every individual velocity and the entire collision sequence](../ThreeBody/SpatialWeightAtomless.lean#L24). It crowds a lot of probability near the first collision setting. For every sufficiently small target, [Lean proves](../ThreeBody/SpatialWeightFourth.lean#L46)

```math
25R^{1/4}\le\mu(S_R)\le51R^{1/4}.
```

The ratio to $`R^{1/3}`$ [grows without bound](../ThreeBody/SpatialWeightFailure.lean#L17). Among the successful launches, [the fraction that succeed on the first pass approaches one](../ThreeBody/SpatialWeightInstant.lean#L40). These bounds establish the fourth-root scale. They do not determine an exact coefficient for that scale.

## What survives even when the test fails?

Look only at launches that eventually succeed and have **yet to do so** at the deadline. Write $`T_R`$ for the [time scale](Waiting.md#a-clock-set-by-one-orbit). Take any fixed $`z\ge1`$. Of those still waiting at $`zT_R`$, [one quarter are still waiting](../ThreeBody/SpatialWeightDoubling.lean#L45) at $`2zT_R`$ in the small-target limit. Only the local assumption with $`a>0`$ is needed.

More generally, [multiplying a late deadline by a factor](../ThreeBody/SpatialWeightDoubling.lean#L35) $`d\ge1`$ leaves a limiting fraction $`1/d^2`$. Even for the counterexample, this controls the few late successes left after the first pass.

## Scope and related work

The results concern one random initial velocity in a system where the third body is already escaping. [Haim and Katz](https://academic.oup.com/mnras/article/479/3/3155/5039666) study extreme approaches in hierarchical triples using numerical simulations. [Ginat and Perets](https://journals.aps.org/prx/abstract/10.1103/PhysRevX.11.031020) model binary–single encounters statistically, including repeated three-body interactions. The ensemble and the event being counted matter when comparing exponents. These proofs give no general collision probability for a star cluster.

## Check the proof

After [setting up Lean](Verification.md), run

```sh
lake build ThreeBody.SpatialWeightResults
lake env leanchecker --fresh ThreeBody.SpatialWeightResults
```

See the [fixed-speed](../ThreeBody/SpatialWeightResults.lean#L57) and [fixed-energy](../ThreeBody/SpatialWeightResults.lean#L60) results. The [same calibration](../ThreeBody/SpatialWeightResults.lean#L19) applies to every distribution tested for a given launch family.
