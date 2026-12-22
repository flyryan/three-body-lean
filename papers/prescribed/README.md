# Three distances at prescribed rates

[Paper](Prescribed.pdf) · [Sharpness theorem](Separated.lean#L5573) · [Least order](Separated.lean#L5625) · [Verification](Verification.md)

Fix the three labelled masses, gravity, three distinct positions in space and any compatible rates of the three distances. **Which derivative is the last one needed to identify all three distance functions?**

| Initial configuration | Least order |
| --- | ---: |
| Collinear | 2 |
| Nonequilateral triangle | 3 |
| Equilateral, rates not all equal | 4 |
| Equilateral, equal rates | 5 |

Order $`k`$ includes the values and every derivative through $`k`$, in physical time. Agreement determines the maximal interval in both directions and every labelled distance on it, including binary encounters. The [continuation convention](Separated.lean#L260) and [maximality hypotheses](Separated.lean#L295) are stated on page 3.

Each row is sharp at **every** admissible choice of the data. Given $`d`$ strictly between zero and half the shortest initial distance, there are two motions starting at those positions and rates whose first discrepancy is at order $`k`$. Both satisfy

```math
\min_{i \lt j}\lVert q_i(t)-q_j(t)\rVert \gt d(1+|t|)\qquad(t\in\mathbb{R}).
```

The minimum concerns the whole class of admissible initial velocities. The theorem does not prescribe their energy or angular momentum.

## Where the proof lives

1. [Compare the derivatives](Separated.lean#L2739). The rows of squared lengths, radial products and squared speeds leave one mixed product undetermined. If the products differ between two motions with matching rows, the first discrepancy in the lengths occurs three orders after the first inequality among the sides in one motion. If the sides stay equal, that product can remain hidden.
2. [Pass to the entire interval](Separated.lean#L3687). Equal Gram matrices give a single change of frame. If all three rows coincide, the two triangles remain equilateral with the same side length.
3. [Construct velocities at the prescribed rates](Separated.lean#L4684). Opposite rotations preserve the rows. [Increasing their magnitude](Separated.lean#L5532) and applying the [global separation estimate](Separated.lean#L5333) gives the sharp examples.

The [uniform fifth-order theorem](https://github.com/flyryan/three-body-lean/blob/33fb2df79e2735b10bd5cc2e5a9127f01dfde441/ThreeBody/SpatialSideFive.lean#L37) and its [fixed example](https://github.com/flyryan/three-body-lean/blob/33fb2df79e2735b10bd5cc2e5a9127f01dfde441/ThreeBody/SpatialSideSharp.lean#L48) give useful points of comparison. Here the positions and rates may be specified in advance.

Ryan Duff directed the research. OpenAI Codex developed the arguments, wrote the Lean proofs and prepared the paper. The checks include an independent AI-assisted review. They do not constitute human peer review.
