# Counting visits for all future time

[Subject index](README.md#computing-the-motion-of-a-triangle) · [Reader’s guide](../Motion.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

<details>
<summary>Definitions and results used below</summary>

* [AI · Escape, bounded motion and repeated returns](final_motions.md)
* [BF · Counting strict close approaches](encounter_count.md)

</details>

Fix a labeled pair and a rational cutoff $`c>0`$. Count its strict local minima of distance below $`c`$ on the open future lifetime, continuing through isolated binaries. Do not count the initial time or a final triple collision. Let $`N_c`$ be the answer, allowing infinity. Infinite counts are represented by the same continuous convention as extended lifetimes, namely $`N_c/(1+N_c)`$ with infinity mapped to 1.

**Proposed theorem BG.** For initial data given by real names, the following degrees are exact.

| Question | Degree |
|:--|:--|
| Compute $`N_c`$, allowing infinity | $`\mathrm{Sort}`$ |
| Decide whether $`N_c`$ is finite | $`\mathrm{FIN}`$ |
| Return $`N_c`$ on the promise it is finite | $`\mathrm C_{\mathbb N}`$ |
| Compute the two counts for the past and future | $`\mathrm{Sort}\times\mathrm{Sort}`$ |

The lower bounds hold with the rational masses, $`G=1`$, fixed energy $`-1/4`$ and nonzero angular momentum of Theorem AI, with a uniform positive lower bound on **every** pair distance for all time. One direction permits the fixed rational noncollinear placement of AI and just one real velocity parameter. For two directions the placement may vary. The proof gives $`c=1001/1000`$. Changing the length unit by a positive rational factor and time by its $`3/2`$ power gives the same conclusions at any prescribed positive rational cutoff with correspondingly rescaled constants. These statements concern true real inputs and do not settle a discrete decision problem with only rational velocities.

In particular the obstruction to an all-time count persists for complete collision-free trajectories with simple qualifying minima, even when none of the distances at the counted minima are close to the threshold. On the other hand Theorem BF gives a terminating procedure for the finite-window problem with strict margins.

## A countable family of finite tests

Enumerate the strict disjoint-interval witnesses of the finite-window argument, at all positive rational times on prefixes proved to exist by the regularized solver. Use dovetailing, since some requested prefixes may exceed the lifetime. This enumerates increasing lower bounds for $`N_c`$ with limit exactly $`N_c`$. Emit one zero for each unit increase and pad the stream with ones, ensuring every pending zero is eventually emitted. Sorting the zeros first gives the count, including infinity. Equivalently the sorted stream answers all tests $`N_c\ge k`$. Each such test is computable from the extended count by separating the consecutive integers in the chosen compactification. The finite-versus-infinite question is whether the stream contains finitely many zeros. Under the finite promise a bound on the last zero suffices. Use two streams for the two directions. This proves the upper bounds.

## One close approach at each central passage

In the positive-mass spatial system of AI use either base body and the axial body. Their distance is $`D=\sqrt{r^2+z^2}`$. We give explicit margins. Write $`\delta=10^{-8}`$ and use the constants of (AI4). Multiplying the energy identity (AI3) by $`4r^2`$ gives

```math
       (r-1)^2+4r^2\dot r^2\le e^2+8\epsilon r .
```

For $`r\ge2`$ this is impossible, by comparison at 2 and the derivative inequality beyond it. Thus $`|r-1|,|\dot r|<\delta`$ by $`e^2+16\epsilon<\delta^2`$. If $`|z|\ge 1/10`$, then

```math
 D^2\ge(1-\delta)^2+1/100>c^2 .
```

At each central crossing $`z=0`$ one has $`D<c`$ and $`|p|>19/10`$. For the speed, (AI7) gives a central parabolic value near $`\sqrt{2m}`$ and the small coordinate square in (AI13) may be shrunk to enforce the strict bound. Between successive central sites the high joins have $`|z|\ge Z`$ and the short legs on either side of each site are monotone in $`z`$. The outermost parabolic tails are monotone too.

Throughout each passage through $`|z|\le1/10`$, $`|\ddot z|\le (2+\epsilon)/(10(1-\delta)^3)<21/100`$. Integrate $`d(p^2)/dz=2\ddot z`$ from the crossing, in either direction until the edge of the strip. It gives $`|p|>3/2`$ throughout, with no possible earlier turn. Moreover

```math
  \frac12(D^2)''=\dot r^2+r\ddot r+p^2+z\ddot z
    \ge \frac94-\frac{1/4+\epsilon}{1-\delta}-\frac{21}{1000}>1 .
```

The endpoint derivatives of $`D^2/2`$ have opposite strict signs since $`|zp|\ge 3/20`$ and $`|r\dot r|<(1+\delta)\delta`$. Hence there is exactly one strict qualifying minimum in each complete passage. Its distance is at most $`1+\delta`$ and its second derivative is positive. All other times outside these strips have distance above the cutoff. The rational checks (`verify_encounter_count.py`) verify these numerical inequalities. They do not replace the proof of the return construction.

## Reading arbitrary waiting times

Use the contraction and stream encoding of Theorem AI. Each mark in the input now creates **two** consecutive joins. Use the coding integer $`N+k`$ on the first join after a wait of $`k`$ unmarked entries, and $`N`$ on the second. This is also the original procedure applied to a stream in which each marked entry is duplicated. A terminal direction uses the parabolic prescription. The same computable construction of real initial data works without knowing whether there will be a last mark.

Start at the first site in the two-sided construction. In the fixed-placement construction use the specified small positive height on the first outgoing leg, taken smaller than $`1/10`$. Each subsequent site supplies one complete passage. There can be at most one further qualifying minimum in the initial partial passage in each direction. No decision about this one minimum is necessary. For $`k`$ marks the eventual count therefore satisfies

```math
                   2k\le N_c\le 2k+1,
```

and infinitely many marks give infinitely many qualifying minima. The count answers the sorted-stream question at each index by testing $`N_c\ge 2j`$. It decides whether the input has finitely many marks. On the finite promise the exact number of marks allows waiting for all of them and reporting the last index, with the empty stream of marks treated separately. The two-sided construction takes independent streams on the two sides, with the same at-most-one ambiguity at the common site. This proves the lower bounds. $`\square`$

For the sum over all pairs at the displayed cutoff both axial gaps have the same minima and the base distance $`2r`$ is always larger than $`c`$. The count is then twice the one-pair count. This additional statement counts pair events separately and requires no time tie-breaking rule.
