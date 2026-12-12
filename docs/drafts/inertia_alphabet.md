# Prescribed size readings on a fixed clock

[Subject index](README.md#reading-the-motion-from-its-size) · [Reader’s guide](../SizeRecords.md) · [Lean coverage](../ProofIndex.md) · [Example check](../../checks/research/verify_lineup.py)

**Research draft.** The full argument has not been verified in Lean.

This proposal relies on [the unequal-mass construction](exact_words_check.md). The [reproducible checks](../../checks/README.md#checking-prescribed-lineups) cover local dynamics, timing estimates and separation of the three reading bands.

<details>
<summary>Definitions and results used below</summary>

* [AJ · Sampling one bounded orbit at fixed times](fixed_orbit.md)
* [AW · Prescribed lineups from one fixed triangle](exact_words_check.md)

</details>

Can the freedom in the order of the line-ups be detected without waiting for any particular event? Here even the times of observation can be fixed in advance. Use just the centered moment of inertia

```math
                I(t)=\sum_i m_i|q_i(t)-q_{\rm cm}(t)|^2 .
```

The initial placements, masses, energy and angular momentum will be the same for every record.

**Proposed theorem AX.** Use the unequal-mass, rational placement (AW1) of Theorem AW. Keep the three masses unchanged. To use integer observation times, put $`c=439/250`$ and take

```math
          G=c^2(937/5625),\qquad E=-c^2/2,\qquad J=c\,2^{-64}.
```

There is a compact set of initial velocities with zero center velocity and these values of $`E,J`$, all of whose motions stay bounded and collision-free for all positive time. Every infinite sequence of the symbols $`1,2,3`$ can be realized by selecting velocities in the set, with the following readings for **every** $`k\ge0`$.

| Desired symbol $`b_k`$ | Range containing $`I(6k+1)`$ |
|:---:|:---:|
| 1 | $`(1.1306,1.1310)`$ |
| 2 | $`(1.1339,1.1343)`$ |
| 3 | $`(1.1372,1.1376)`$ |

All distances stay above one common positive constant. The words need no restrictions on repetitions. The same statement holds on an open neighborhood of the parameters and initial placement, keeping the displayed reading bands. The existence assertions use exact real velocities.

There is an effective version. From the first $`O(p+1)`$ desired symbols one can compute the chosen initial velocity to $`p`$ binary places in polynomial bit work. Conversely, on this set the first $`k+1`$ readings can be distinguished using polynomial work in $`k+1`$ and $`O(k+1)`$ places of the velocity. Linear worst-case input precision is necessary even at this fixed tolerance. The constants can be very large. This last assertion concerns the amount of **information**, without a claim that the underlying computations are fast in practice.

## Unequal durations as a clock correction

We first use the original time of AW. Let $`s_i`$ be the instant of the $`i`$th small minimum, including the initial one with $`-10^{-50}<s_0<0`$. The initial offset follows from (AW9) and $`t'=a^3`$. Call the two half lengths of the $`i`$th letter **in physical time** $`u_i,v_i`$. Its crossing occurs at $`s_i+u_i`$ and $`s_{i+1}=s_i+u_i+v_i`$. The [interval checks](../../checks/research/verify_lineup.py) for that system give, for each signed letter, the following centers with the indicated errors on both halves. Values at a line-up are taken before or after reversal with the same $`I`$.

| Middle label $`l`$ | Half duration, error below $`10^{-6}`$ | $`I`$ at the contact, error below $`2\cdot10^{-5}`$ |
|:---:|---:|---:|
| 1 | 1.755201 | 1.13077 |
| 2 | 1.755955 | 1.13408 |
| 3 | 1.756621 | 1.13735 |

The size derivative at contact has modulus below $`3\cdot10^{-6}`$ since $`\dot I=2av`$, $`a<1.04`$ and the radial variable $`|v|<10^{-6}`$ in (AW2). At a contact every distance is above $`.69`$ because $`a>1`$. For a time within $`.006`$ of the contact every distance stays above $`.4`$. Indeed until the first failure in either direction $`U\le.5/.4`$ and each body has speed below two by energy. Relative speed below four suffices. Consequently $`|\ddot I|=|4E+2U|<5`$ there. The total inertia error from the listed center at such an instant is below

```math
                .00002+3\cdot10^{-6}(.006)+\tfrac52(.006)^2
                    <.00012 .
```

This proves the three separated bands whenever the timing error is small enough.

We need a bound on how much a future choice can change an earlier time. Two one-sided words agreeing for the first $`i`$ letters have

```math
                         |s_i-\widetilde s_i|<5\cdot10^{-6}.      \tag{AX1}
```

Indeed, for each signed half the terminal disk of AW gives a time coordinate of radius below $`5\cdot10^{-7}`$ throughout the complex parameter disk. This also holds after the initial placement substitution. In the last common letter use the full diameter for each half. At an earlier letter $`r\le i-2`$, normalized fixed-point coordinates at all sites on which its row depends differ by at most $`\lambda^{i-2-r}`$, by (AW7). The first row already includes the analytic substitution in (AW8)–(AW9). The Cauchy estimate gives a Lipschitz bound $`10^{-6}`$ per half. Thus the total difference, including the negligible initial offset, is below

```math
             10^{-50}+2\cdot10^{-6}\left(1+\frac{1}{1-.022}\right)
                            <5\cdot10^{-6}.
```

The summation matters here. A small worst-case time error repeated without this estimate could grow without bound.

Take $`a_*=1.756`$. Start each block of three letters with the requested symbol $`b_k`$. At the start, $`i=3k`$, define

```math
                            e_i=s_i-2ia_* .
```

We can estimate $`e_i`$ to within $`10^{-5}`$ **before** setting the letters of the block. Complete the assigned prefix by all ones, evaluate the hypothetical time by AW within $`10^{-6}`$ using a fixed deterministic dyadic algorithm and apply (AX1). When the estimate is nonnegative use two letters 1 after $`b_k`$. When it is negative use two letters 3.

We verify the invariant $`|e_{3k}|\le.005`$. The change across the block is within $`6\cdot10^{-6}`$ of $`2(x+2y-3a_*)`$, where $`x`$ is the duration center for the desired symbol and $`y`$ that of a correction letter. With two short corrections the change lies between $`-.00481`$ and $`-.00194`$, and the previous error was at least $`-.00001`$. With two long corrections the change lies between $`.00087`$ and $`.00374`$, and the previous error was at most $`.00001`$. Both cases preserve the invariant, which holds initially. These bounds apply to the eventual infinite word because (AX1) was uniform over **all** completions. The desired crossing therefore lies within $`.006`$ of $`(6k+1)a_*`$. Replacing $`q(t)`$ by $`q(ct)`$ with $`c=a_*`$ gives the stated units.

The space of all one-sided coded words is compact and the initial velocity map from AW is continuous. One can take its full image as a compact containing set for the chosen velocities, or restrict to the block construction. In the latter case each decision depends only on the finite prefix and the fixed hypothetical completion, so the map from requested records to velocities is continuous as well. The strict inequalities give the claimed persistence after shrinking the neighborhood if necessary.

## Precision, complexity and rational finite records

To assign the first $`n`$ letters costs polynomial work in $`n+1`$ given the requested symbols. Each hypothetical time is a sum of at most $`2n`$ bounded half lengths and the initial offset. The total to the fixed accuracy costs polynomial work by (AW7), with $`O(\log(n+2))`$ additional places in the constituent times for summation. Appending ones in the hypothetical computations never asks for a later requested symbol. The velocity computation follows by AW.

For the converse use the compact collision-free bounds. The center is constant. Energy bounds all velocities, and there is a compact regular tube of fixed thickness on which the Newton field has bounded derivatives. The cost and precision estimate follows either from short Taylor disks as in AW and the exponential perturbation bound on the tube, or from Theorems AA and AF. At the fixed precision in $`I`$, a sufficiently accurate **fixed** position tolerance suffices. This works also for the enclosing times and for every intermediate time, and gives a neighborhood of radius $`2^{-C(k+1)}`$ with the same answers through $`k`$. The constant $`C`$ is uniform over the constructed set.

Linear precision is necessary in the dyadic approximation model. For every $`k`$ take records differing first at $`k`$. The first $`3k`$ letters agree by the deterministic scheduling rule. Equations (AW7)–(AW9) and uniform smoothness of the reconstruction bound the difference of their velocities by $`C'\lambda^{3k-1}`$ for $`k\ge1`$. For every precision below a positive linear function of $`k`$ a common dyadic answer exists in each coordinate. No algorithm using only those precisions can give the correct last reading on both inputs.

With $`k`$ written in binary the record of one polynomial-time computable real velocity can therefore represent every language in deterministic time $`2^{O(m)}`$ on strings of length $`m`$, with $`k`$ carrying the string after a leading one. In detail, choose the desired symbols by such a decider, using 1 for rejection and 3 for acceptance. The first $`O(p+1)`$ answers take polynomial time in $`p+1`$ because the indices are $`O(p+1)`$. The constructed name is polynomial-time. Conversely a polynomial-time name and the linear precision bound give $`2^{O(m)}`$ bit work. As in Theorem AJ, the language of padded, exponentially bounded machine acceptance gives one fixed $`\mathsf{EXPTIME}`$-complete threshold record. To see the padding argument directly, use the test whether the encoded machine accepts its encoded input within $`2^m`$ steps, with $`m`$ the total encoded length including an ignored suffix. A universal simulation with polynomial overhead is in $`2^{O(m)}`$. For each $`\mathsf{EXPTIME}`$ decider with bound $`2^{p(l)}`$ on strings of length $`l`$, pad the encoded decider and string to at least $`p(l)`$ characters. This is a polynomial-time many-one reduction. For the threshold one can use $`I>1.134`$, since only 1 and 3 are requested. This is information encoded in the initial data. The theorem does not simulate an arbitrary program from a rational launch.

**Rational finite records.** There are also fixed rational masses, placement, $`G,E,J`$, all with the indicated signs and the masses unequal, for which **every finite record of length $`n`$** can be realized by rational velocities of $`O(n+1)`$ bits each. These velocities preserve $`E,J`$ exactly. There is a construction of polynomial bit cost in $`n+1`$. This is a statement up to the last requested time.

Here are details about the fixed constants. Work inside the open neighborhood above. Choose a nearby rational triangle with all three lengths rational. For example use the same rational base, and intersect rays at its two endpoints with rational directions of unit length approximating the required rays. The stereographic parametrization of the circle gives such directions. The two parameters of the intersection are rational and positive, as is the base length. Translation to a rational center and the choice of rational masses cause no difficulty. Fix rational $`G`$ nearby. Choose rational centered velocities close to one of the nonradially constrained launches. More explicitly require that the centered velocity not be the pure rotation of minimum kinetic energy at its spin. This holds for (AW1) since $`v>0`$ there. These rational velocities define nearby rational $`E,J`$ by the energy and angular momentum equations. Fix those values. All infinite records still exist with real velocities by the open estimates. If desired the finite choices may be made by enumerating nearby rational data and verifying the strict tests with the modified coefficients. Only existence of one such choice is needed.

On the affine rational velocity subspace of fixed center velocity and spin the energy equation is a positive definite ellipsoid with the chosen rational point $`P`$. Its center $`O`$ is rational by the linear equations. Use $`P`$ or $`2O-P`$ as projection point, choosing one at a distance bounded away from zero from the desired exact velocity. The line along a direction $`w`$ from that point $`P_*`$ meets the ellipsoid again at

```math
              P_*-\frac{2\langle P_*-O,w\rangle_m}{\langle w,w\rangle_m}w
```

in the mass metric. Approximate the chord direction in a fixed rational basis within $`2^{-C'(n+1)}`$ with $`C'`$ sufficiently large. The rational result has the asserted bit length and stays in the valid tube through the required times. The precision argument supplies polynomial work by appending any fixed continuation to the finite record. This last step gives no guarantee of collision avoidance or specified readings after the finite horizon. $`\square`$
