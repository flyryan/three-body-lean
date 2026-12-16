# The sideways velocity for infinitely many near misses

[Starting positions](NearMisses.md#starting-positions-and-velocities) · [Uniqueness](../ThreeBody/SpaceFlyoutLinkUnique.lean#L52) · [Velocity calculation](../ThreeBody/SpaceFlyoutTuneOutput.lean#L22) · [Examples to run](../KickRun.lean) · [Proof index](AuditTuning.md)

Send one body away at speed one. Leave the other two a unit apart and give them tiny, opposite sideways velocities. **Which velocities make them miss each other forever, by distances that shrink to zero?**

For [this arrangement of three equal masses](NearMisses.md), their relative sideways velocity is about **−0.000001804**. A formula using only the launch data puts it between **−0.0000018040031** and **−0.0000018032046**. [Lean checks both endpoints](../ThreeBody/SpaceFlyoutKickBounds.lean#L66). The exact velocity is a real number. We can calculate it to any requested absolute error.

## What is unique

The gravitational constant and all three masses equal one. Start A at $`(300,400)`$ and send it directly outward at speed $`p\ge1`$. Start B and C at $`(-1/2,0)`$ and $`(1/2,0)`$. Give B vertical velocity $`-k/2`$ and C vertical velocity $`k/2`$. Both horizontal velocities are zero. We vary only $`k`$ in $`[-0.01,0.01]`$.

Here we use the relative angular momentum per unit of reduced mass. It is twice the rate at which the line between the bodies sweeps out area, with a sign for the direction. It starts at $`k`$. A pulls on B and C with slightly different forces, changing that number. As A recedes, the pair’s relative angular momentum [approaches a limit](../ThreeBody/SpaceFlyoutLinkTarget.lean#L63). Call the final signed angular momentum $`F(p,k)`$.

* For each $`p\ge 1`$, [exactly one](../ThreeBody/SpaceFlyoutLinkUnique.lean#L52) $`k=k_*(p)`$ in the stated interval gives $`F(p,k)=0`$. The proof also gives $`-1/50000\le k_*<0`$.
* We can instead choose the total energy in the center-of-mass frame. Every $`e\ge-2/3`$ gives [a unique pair](../ThreeBody/SpaceFlyoutLinkUnique.lean#L67) $`(p,k)`$ in this family with energy $`e`$ and final angular momentum zero. The speed-one example has energy below this range. It uses the fixed-speed theorem.
* For the [selected launch](../ThreeBody/SpaceFlyoutTuneOutput.lean#L57), A recedes forever. B and C have strictly negative relative angular momentum at every finite future time and never touch. At successive closest passes, their separation [shrinks like the inverse fourth power of time](NearMisses.md#what-happens).
* We can also [specify any final signed value](../ThreeBody/SpaceFlyoutTuneInverse.lean#L50) $`|w|\le499/50000`$ in place of zero. [The computation](../ThreeBody/SpaceFlyoutTuneCommand.lean#L47) works at fixed speed or fixed energy. A nonzero target guarantees a positive lower bound on late separations. Whether there is an earlier collision depends on [the exact launch velocity](Collisions.md#the-collision-sequence).

These are statements about this launch family. The [construction for arbitrary masses](Integrals.md) lets us choose more physical quantities. Its proof leaves some starting data implicit.

## Why the answer is unique

Comparing two motions is delicate near contact. Tiny changes in arrival time can put the pair on opposite sides of a close pass. The proof [changes the clock](../ThreeBody/SpaceFlyoutLinkClock.lean) for each trial motion. It compares their positions and velocities in coordinates that stay finite even if a trial has a collision. A [bound on the accumulated difference in torque](../ThreeBody/SpaceFlyoutLinkCarry.lean#L51) survives the limit as time goes to infinity.

If $`p`$ is fixed and $`k\ge l`$, [the result](../ThreeBody/SpaceFlyoutLinkMonotone.lean#L55) is

```math
\frac{159}{160}(k-l)\le F(p,k)-F(p,l)\le\frac{161}{160}(k-l).
```

So the final angular momentum increases strictly with the initial sideways velocity. The same bounds hold [along a fixed energy level](../ThreeBody/SpaceFlyoutLinkMonotone.lean#L71) for the stated energies. For two different outward speeds the zeroes satisfy a separate [sensitivity bound](../ThreeBody/SpaceFlyoutLinkUnique.lean#L33),

```math
480\max\!\left(1,\frac{\min(p,q)}2\right)
\left|k_*(p)-k_*(q)\right|\le |p-q|.
```

**Rounding matters.** If you miss the exact target by any nonzero amount, the first inequality forces a nonzero final angular momentum. The pair then [stays a positive distance apart after some time](../ThreeBody/SpaceFlyoutReserveOrVisits.lean#L25). Even a very accurate decimal can change the long-term answer.

The [derivative of the final signed angular momentum](Sensitivity.md#one-multiplier-for-all-three) stays between 0.99375 and 1.00625 in the open interval. It exists even when the trial launch causes a collision.

## A calculation without following the orbit

In the zero-target case define

```math
C(p)=\frac9{5\,000\,000}\left(1+\frac1{500p^2}\right)
      +\frac6{25}\frac{p^2}{500^4}.
```

For every $`p\ge1`$, [Lean bounds the error](../ThreeBody/SpaceFlyoutKickBounds.lean#L36) by

```math
\left|k_*(p)+\frac{C(p)}{p}\right|
\le\frac{0.00019+0.000006p^2}{491000p}.
```

The expression comes from [adding correction terms](../ThreeBody/SpaceFlyoutKickMain.lean#L38) to the pair's angular momentum. Two [derivative identities](../ThreeBody/SpaceFlyoutKickVirial.lean#L47) cancel much of the effect of each swing of the pair. The corrected quantity tends to zero. An [integrable bound on its derivative](../ThreeBody/SpaceFlyoutKickEvaluate.lean#L67) therefore bounds its initial value. This estimates the total effect of infinitely many swings from the starting data.

| Outward speed | Estimate of the relative sideways velocity | Guaranteed interval with endpoints rounded outward |
| ---: | ---: | --- |
| 1 | −0.00000180360384 | [−0.0000018040031, −0.0000018032046] |
| 5 | −0.000000360048 | [−0.0000003601865, −0.0000003599095] |

One consequence can be checked without computing extra digits. If the answer were a constant divided by speed, multiplying the second interval by five would bring it back to the first. [The two intervals are disjoint](../ThreeBody/SpaceFlyoutKickBounds.lean#L78).

## Run the examples

After [installing the pinned toolchain and dependencies](Verification.md), run these commands from the repository root.

```sh
lake build ThreeBody.SpaceFlyoutTuneWarm
lake env lean --run KickRun.lean
```

[The example program](../KickRun.lean) prints seven choices of speed (`p`), then seven choices of energy (`e`). Each row contains the input type, its value, a rational approximation to $`k`$ and the maximum absolute error. For example,

```text
p 1 -266164947574717/147573952589676412928 1/2147483648
```

The last column means an absolute error of at most $`2^{-31}`$, about $`4.66\times10^{-10}`$. That is a bound on the velocity itself. The number of correct significant digits depends on its size. The short formula gives a tighter interval in some cases, including both rows in the table.

The [fixed-speed evaluator](../ThreeBody/SpaceFlyoutTuneWarm.lean#L51) works this way for $`1\le p\le31`$. The [fixed-energy evaluator](../ThreeBody/SpaceFlyoutTuneWarm.lean#L74) does too for $`-2/3\le e\le319`$. At this precision neither evaluator has to integrate the equations of motion. In the energy case the evaluator first estimates the outward speed at zero transverse velocity. [A separate bound](../ThreeBody/SpaceFlyoutTuneSeed.lean#L60) covers the effect of the true transverse velocity.

## What happens if you ask for more digits?

**For a zero target**, a [polynomial calculation](Wave.md) can narrow the interval without calculating any trajectory. At speed one a run at order 12 gave a width below $`2^{-83}`$. Lean proves the bound whenever the calculation succeeds. At some inputs a higher order may yield little or no improvement.

**For any requested accuracy**, the next method calculates trial orbits.

The inputs can be programs that return rational numbers at any requested precision, together with proofs of their accuracy. For a trial velocity, a [search for a sufficiently late observation](../ThreeBody/SpaceFlyoutTuneRead.lean#L33) controls the remaining error in $`F`$. It allows for possible collisions on trial trajectories.

For a desired limit $`w`$ the correction takes the current trial value, subtracts the computed limit and adds $`w`$. It keeps the next trial inside the allowed interval. The [exact correction](../ThreeBody/SpaceFlyoutTuneInverse.lean#L61) reduces the error by a factor of at least 160. Even with rounding and approximate observations, [one step gains seven bits of absolute accuracy](../ThreeBody/SpaceFlyoutTuneIterate.lean#L32). This proves termination for any requested precision. How much work each observation takes is a separate question. The fourteen examples from `KickRun.lean` test the short formula only.

To replay the proof from its imports, use

```sh
lake env leanchecker --fresh ThreeBody.SpaceFlyoutTuneWarm
```

## Earlier work and questions for review

In [chapter II, section 16 of his 1943 thesis](https://www.numdam.org/item/THESE_1943__252__1_0.pdf#page=45), Jacques Lévy used continuity and a change of sign to find initial conditions with vanishing limiting angular momentum. In [section 19](https://www.numdam.org/item/THESE_1943__252__1_0.pdf#page=50) he discussed the sets of such motions. The idea of varying a launch to reach this limit goes back at least that far.

The points to compare with earlier work are the **explicit two-sided bound on changes in final angular momentum**, **uniqueness at fixed speed and fixed energy within this family**, and the **error bound calculated from launch data**. Independent review should check the comparison of the two clocks through possible trial collisions and the cancellation used in the error estimate. No priority claim is made.
