# How accurate are the predictions if the starting speeds change?

[Seven passes](Seven.md) · [Lean theorem](../ThreeBody/SpatialTransportPredictions.lean#L31) · [Proof of the comparison](AuditPredictions.md) · [Proof of the error bounds](AuditTransport.md) · [Reproduce the calculation](../checks/README.md#tracking-signed-errors)

For each close pass we have two formulas. One predicts when the pair will be closest. The other predicts the distance between them at that moment. Each formula comes with a proposed error allowance. We can test all fourteen against the equations of motion.

Multiply the three starting velocities by the same number, $`\lambda`$. The original experiment has $`\lambda=1`$. At every speed in the following interval, **the true error is less than a quarter of the stated allowance for every formula**, provided the [trajectory check](../ThreeBody/SpatialTransportPredictions.lean#L42) succeeds.

```math
|\lambda-1| \le 500\cdot 2^{-144} \approx 2.24\times10^{-41}.
```

The interval is small. It includes every real number between the endpoints and the endpoints themselves. Lean’s program accepted all 478 steps, including a check of how the errors change with the starting data. Lean’s kernel verified the implication from acceptance to the error bounds. The large files went through the program outside the kernel.

## Making sure we are predicting the right event

A formula for the fifth pass could refer to the wrong pair if we missed an earlier pass between samples. The [visit test](Crossings.md) follows every pair between steps. It accounts for all seven entries below 0.6, the seven minima and all seven exits through time 12. Each minimum lies in its own short time interval. B and C come closest on visit five. The [proof](../ThreeBody/SpatialTransportPredictions.lean#L23) uses those same seven minima in the comparison with the formulas.

## Where the quarter comes from

Each prediction is a polynomial $`P(x)`$ of degree at most 12, evaluated at $`x=\lambda/2`$. Write its error allowance as $`R`$. The coefficients and the allowance share a denominator of $`2^{96}`$. We can therefore compare the following quantities using integers.

1. The [trajectory bounds](../ThreeBody/SpatialResponseQuarter.lean#L45) put the true time or distance within $`R/6`$ of the prediction at the **original** speed, even as the actual starting data vary within the tested limits.
2. How far can the prediction itself move? On $`[-1,1]`$, a change of $`h`$ in the input changes the power $`x^j`$ by at most $`j|h|`$. For each polynomial with coefficients $`c_j`$, [Lean checks](../ThreeBody/SpatialResponseSlope.lean#L47) the sum below. It follows that [the prediction moves by at most one twelfth of the allowance](../ThreeBody/SpatialResponseVariation.lean#L27) when $`|x-1/2|\le 2^{-85}`$.

```math
\sum_{j=1}^{12}j|c_j|\le \frac{2^{85}R}{12}.
```

Adding these two bounds gives [one quarter](../ThreeBody/SpatialResponseQuarter.lean#L27). The first step limits the starting range for this tighter guarantee. For the full allowance, [a separate check](Ribbon.md) covers every multiplier from −2 to 2.

## What else can change at the same time?

Let $`\varepsilon=2^{-144}`$. The largest starting velocity coordinate in absolute value is $`1/500`$. Changing the multiplier uses at most $`|\lambda-1|/500`$ of the available error in any velocity coordinate.

The [combined theorem](../ThreeBody/SpatialTransportPredictions.lean#L31) allows each velocity coordinate to change by a further $`\varepsilon-|\lambda-1|/500`$ in either direction. Each position coordinate, each mass and the strength of gravity can change independently by up to $`\varepsilon`$. We still evaluate the fourteen formulas at $`\lambda/2`$.

Two calculations use the same comparison. [Tracking signs](Transport.md) gives the interval above. A [separate check with scalar error bounds](../ThreeBody/SpatialResponseResult.lean#L43) works with $`\varepsilon=2^{-256}`$ and [one trajectory file](../checks/README.md#checking-the-speed-formulas). If we only ask which pair comes close and which pass is closest, [the speed range](../ThreeBody/SpatialTransportPredictions.lean#L48) extends to $`|\lambda-1|\le 500\cdot 2^{-41}`$.

The full experiment runs from $`\lambda=-2`$ to $`2`$. Proving the same accuracy over that range would require following how each encounter changes with speed. Bounding a whole family by a single set of encounter times loses that information.
