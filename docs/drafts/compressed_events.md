# Counting encounters without listing each one

[Subject index](README.md#prediction-and-computational-cost) · [Reader’s guide](../Prediction.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

<details>
<summary>Definitions and results used below</summary>

* [AA · Predicting positions through close encounters](fast_forecast.md)

</details>

The bit bound of Theorem AA also gives a count algorithm under an observable nondegeneracy condition. It need not have running time proportional to the answer. The distinction matters in the spatial example with at least $`100n^3`$ close approaches at fixed energy, angular momentum and initial size, for initial data of description length $`O(\log(2+n))`$ using radicals.

For a selected pair define the common increasing parameter $`\ell`$ and the test functions

```math
 d\ell/dt=\sum_{a < b}1/r_{ab},\qquad
            g=dr_{ij}/d\ell,\qquad g_1=dg/d\ell .                \tag{AC1}
```

At a binary take the continuous analytic extensions in the regularized parameter. Specify a physical time window $`[t_0,t_1]\subset[0,H]`$ of positive length and a positive rational cutoff $`c`$. Count strict local minima of $`r_{ij}`$ in the **open** window with distance strictly below $`c`$. One may also omit the cutoff.

**Theorem AC.** Under the assumptions of Theorem AA suppose $`g`$ is nonzero at the two endpoints, all its zeros on the window are simple in $`\ell`$, and no such zero has $`r_{ij}=c`$. A binary of the observed pair always gives a simple zero, irrespective of the singular physical velocity. Let $`2^{-m}`$ be a lower bound for all of

```math
 |g(t_0)|,\quad |g(t_1)|,\quad
       \min(|g|+|g_1|),\quad \min(|g|+|r_{ij}-c|),               \tag{AC2}
```

where minima are over the window and the last is dropped without a cutoff. The algorithm returns the exact integer count in binary and, for any requested index, the time, positions and distance of that event to error $`2^{-n}`$. Its bit work is polynomial in $`B,\Gamma,m,n`$ and the lengths of the queries. The margin can be discovered during the computation. There is no extra term proportional to the number of encounters.

The condition on *all* zeros of the distance derivative is useful even when only near minima matter. For several pairs the statements apply separately using the smallest margin. To report a merged chronology with ties resolved one needs a convention and additional care about equality or separation between different pairs.

## A single continuous test across the pieces

Let $`\xi`$ be the local phase scaled to $`[0,1]`$ in any short piece of Theorem AA. In ordinary charts $`\ell_\xi`$ is the clock rate times the reciprocal sum. In a binary chart cancel the active denominator against the factor $`|u|^2`$ in the clock. Thus at a binary the product has a strictly positive analytic extension. The active gap is a positive scale times $`|u|^2`$. The other two gaps are ordinary square roots. In particular at an active binary $`g=0`$ and $`g_1>0`$ by $`|w|^2=p/2`$ in (AA9).

Everywhere on each such piece,

```math
      2^{-C B}\le \ell_\xi\le 2^{C B}.
```

Moreover the functions $`g,g_1,r_{ij},t`$ and the physical positions, with two further $`\xi`$ derivatives, are bounded by $`2^{CB}`$ with a possibly larger constant. This follows by the positive clock factors after cancellation and the normalized analytic neighborhoods of Theorem AA. For $`g,g_1`$ one can use

```math
       g=(r_{ij})_\xi/\ell_\xi,\qquad
       g_1=((r_{ij})_{\xi\xi}-g\ell_{\xi\xi})/\ell_\xi^2
```

or apply (AC1) repeatedly in the normalized field. All inverses have analytic extensions on a uniform local complex neighborhood in the scaled variables. For example in a binary chart $`\ell_\xi`$ is a positive scale times a bounded nonzero factor times $`1+r_{\rm active}\sum_{\rm exterior}1/r_{ab}`$. The gap ratios in this expression are bounded. The ordinary step uses starting gap scales and all normalized gaps stay near positive real values.

It follows that piecewise rational-coefficient polynomial approximations to these quantities can be made with errors below any $`2^{-p}`$ in the values and first local derivatives at polynomial cost in $`p+B+\Gamma`$. In a jump, apply (AA13) to the analytic output at the partial phase, also on small complex phase disks. Approximation on a smaller disk controls derivatives by Cauchy's formula. Equivalently take the phase derivative as another output, retaining enough Taylor terms to bound both the function tail and its differentiated tail. The same polynomial approximates $`g`$ and, after differentiation, $`g_\xi`$. Integer cycle indices use identical phase partitions.

Make the approximating test $`G`$ for $`g`$ continuous. On each piece add a linear correction whose values at its ends are the differences between the chosen shared endpoint values and its own endpoint evaluations. For example use the uncorrected left-end value of the piece to the right at each interior seam. The value correction is at most twice the error and the derivative correction at most four times it. At a seam between cycles this uses a polynomial in $`j+1`$ on the next cycle, still polynomial in $`j`$. At a change of block single out the last integer index. This produces only polynomially many formulas. Half-open intervals in the ordered parameter count a zero at a seam exactly once. Derivative signs below are one-sided signs on the piece being used.

## Stability and enumeration

Set $`\delta=2^{-m}`$. Work up to the exact time endpoints first. On any component of $`|g|\le\delta/4`$, $`g_1`$ has constant sign and magnitude at least $`3\delta/4`$. The component is away from the window ends. Its two ends have opposite test signs and it contains exactly one zero. With errors in $`G`$ below $`\delta/8`$ and errors in $`G_\xi`$ below $`\ell_\xi\delta/4`$, every such component contains exactly one zero of $`G`$ with the correct crossing sign. There are no others. This follows by strict monotonicity throughout the component, using continuity across the seams. At each returned root the true gap is on the correct side of $`c`$ by (AC2), since the entire component stays on that side by a margin $`3\delta/4`$. The displacement in $`\ell`$ of corresponding zeros is at most twice the uniform error in $`G`$ divided by $`\delta`$. The bounds on local derivatives and $`\ell_\xi`$ transfer this to physical time and positions. Thus $`p=O(n+m+B)`$ with sufficiently large constant suffices.

For the actual window use the polynomial clock with a tolerance of several times its error. The possible end collars in true time have thickness $`O(2^{-p})`$. The cubic estimate and the local derivative bounds give oscillation at most $`2^{O(B)}2^{-p/3}`$ in $`g`$ there. With a larger constant in $`p`$ they contain no roots of either test. The same argument covers a run stopping just short of the requested end as in Theorem AA.

On a piece family the conditions are polynomial in the integer cycle index $`j`$ and the real phase $`\xi`$. Require $`G=0`$, $`G_\xi>0`$, the clock condition and, when specified, a gap below the cutoff. Use a sign-invariant cylindrical decomposition with $`j`$ first. In these two variables the bit cost is polynomial by [fixed-dimensional real algebraic algorithms](https://www.sciencedirect.com/science/article/pii/S0747717110800057). Over each base cell meeting the allowed integers the contributing cells are graphs of single roots. No open vertical interval can contribute by $`G_\xi>0`$. Count the integers in the base cell as in Theorem AA, respecting open ends. Each graph contributes exactly that count. Sum over cells, phase pieces and blocks. This argument uses no assertion about the physical interpretation at noninteger cycle numbers.

To locate a specified event, sum counts on prefixes of whole blocks, then use binary search on cycle prefixes, then select the phase piece. A univariate sign decomposition in the chosen piece orders its roots, which can be isolated to enough additional bits using the derivative and readout estimates. The number of calls is polynomial since $`\log(2+N)=O(B)`$ in every jump. This also gives a finite compressed description of all the events.

If $`m`$ is unknown, increase the trial precision geometrically. Test lower bounds in (AC2) by the same integer-index sign calculations on the enlarged clock window, with errors subtracted and endpoint tests on both end collars. Use smaller candidate margins to allow slack. These are sufficient conditions that must succeed when the four strict margins hold. Compactness gives some positive margin then. If a margin vanishes, this test need not decide the count. Even at a single simple minimum, allowing the cutoff to vary as an arbitrary real across its exact value makes the integer answer discontinuous. $`\square`$
