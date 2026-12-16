# Prescribed lineups with a minimum separation

[Subject index](README.md#periodic-motion-and-lineups) · [Reader’s guide](../PeriodicMotion.md) · [Lean coverage](../ProofIndex.md) · [Example check](../../checks/research/verify_word_boxes.py)

**Research draft.** The full argument has not been verified in Lean.

<details>
<summary>Definitions and results used below</summary>

* [AW · Prescribed lineups from one fixed triangle](exact_words_check.md)
* [AY · Almost isosceles motion with an escaping body](near_isosceles.md)
* [BA · Repeating orbits at zero angular momentum](zero_momentum_words.md)
* [BC · Orbits that return in a fixed frame](full_braids.md)

</details>

Every list of middle bodies can be realized while all three pair distances stay above $`0.166`$. For comparison, in the equal mass units used here the equilateral triangle at radius one has side one.

**Proposed theorem AZ (computer-assisted).** Use either mass triple and its $`G`$ from Theorem AW, with centered energy $`-1/2`$ and angular momentum $`j=2/5`$. For clarity, the choices are

```math
 (m_1,m_2,m_3;G)=(1,1,1;1/6)
 \quad\text{or}\quad
 ((1800,1875,1950)/1874;\ 937/5625).
```

Every two-sided list of the middle body at successive line-ups occurs **exactly** on a compact uniformly hyperbolic set of the reduced return map. One may prescribe the hemisphere at the initial small turn. There are no other crossings. Every even cyclic list gives a periodic solution modulo rotation. All trajectories in the construction satisfy the common bounds

```math
 \begin{gathered}
     .199 < R=\sqrt I<.87,\qquad
     r_{ik}>.166,\qquad r_{ik}>.49R,\\ \frac{K-j^2/(2R^2)}{U_{\rm phys}}>4\cdot10^{-6}.
 \end{gathered}                                                   \tag{AZ1}
```

Here $`K`$ is centered kinetic energy and $`U_{\rm phys}`$ is the positive physical potential. At the small turns $`R<.204`$. From each such turn to either adjacent line-up takes between $`1.81`$ and $`1.89`$ physical time units. At the contacts $`|w_3|>.89`$ in the normalized shape clock of (AW2). Reflection gives $`j=-2/5`$. The result persists near each specified choice with slightly relaxed bounds.

This gives quantitative examples concerning [Questions 2 and 4 of Moeckel and Montgomery](https://arxiv.org/pdf/1412.2263#page=17). For equal masses at the specified energy, the Euler value is $`5/(6\sqrt2)`$. Indeed the effective kinetic energy available at an Euler shape requires $`R^2-2VR+j^2\le0`$, where $`V=5/(6\sqrt2)`$, and the double root is the circular Euler motion. Thus the example is at about $`68\%`$ of that angular momentum. Existence at this value gives neither the full intervening interval nor the largest possible value. The estimates concern a reduced return, with no assertion that the full physical rotation closes at this fixed angular momentum. No claim about a prescribed common starting triangle is made in Theorem AZ.

## Using the neighboring letters to choose the boxes

Use (AW2)–(AW3), including the convention of reflecting into the north. A small turn is the section $`v=0`$, $`a\le1/2`$, with increasing $`v`$. Each letter is between two small turns. Give the turns alternating signs according to their actual hemisphere. Normalize the data at a turn by **reading toward the adjacent letter of positive sign**. A letter has the sign of the turn before it in actual forward time. At a positive turn use forward time, at a negative turn reverse time and reflect the triangle into the north. Thus for the normalized turn, the positive side has momentum $`+j`$ and the other side, integrated out from the turn in the opposite direction, has $`-j`$. A section tuple is

```math
                     (z_1,z_2,z_3,z_4,T_+,T_-)
```

with $`z`$ as in (AW3) and the two positive half lengths in $`\tau`$. Launch the negative half using $`(z_1,z_2,-z_3,-z_4)`$.

Associate six letters to each turn, three on each side, in its normalized reading order. For every such list $`W`$ choose an untrusted rational center $`c_W`$ and invertible rational matrix $`B_W`$. The actual tuple is

```math
 c_W+B_W\mathop{\mathrm{diag}}\nolimits(\delta,\delta)\,(\xi_+,\xi_-)^t,
 \qquad
 \delta=(22,46,65)\cdot10^{-6},\qquad
 |\xi_\pm|_\infty\le1 .                                          \tag{AZ2}
```

Here $`\xi_\pm`$ are triples. The first belongs to the incident positive letter, the second to the negative one. Each **letter** has six free inputs in total, three from each end. The same six inputs of the two letters incident to a turn supply its single tuple in (AZ2). Thus joining at the turns requires no equation. Mixing the time and position components of (AZ2) matters when $`j`$ is large enough that the two halves strongly influence one another.

At a given letter take the seven-letter list with that letter in the center. Write $`A`$ for its first six, $`B`$ for its last six and $`\mathop{\mathrm{rev}}\nolimits`$ for reversal. The two tables needed are $`(A,\mathop{\mathrm{rev}}\nolimits B)`$ at positive sign and $`(\mathop{\mathrm{rev}}\nolimits A,B)`$ at negative sign. In the first case take the positive half of both entries, in the second the negative half of both. This is just the normalized reading convention. The signs of $`b`$ on the two halves, the reversal of velocities and reflection of $`n_3`$ are exactly as in (AW5). Consequently the six equations

```math
             n_{3,L}=n_{3,R}=0,\quad v_L+v_R=0,\quad
             [n_L,w_L]+[n_R,w_R]=0,\quad
             a_L-a_R=[C,n_L-n_R]=0                              \tag{AZ3}
```

suffice, with $`C`$ the nominal terminal shape on the left and $`[x,y]=x_1y_2-x_2y_1`$. The positive dot products with the equatorial projection of $`C`$ and the negative normal velocities are checked. The energy constraint then matches the normal speeds.

The [seed file](../../checks/research/word_seeds.json) contains nine guesses of six rational numbers per model. To generate the untrusted boxes, first use just one letter on each side. Approximate the six-by-six derivative of the two triples $`(n_3,v,[n,w])`$ at the ends with respect to the turn tuple and use a rounded inverse for the local directions. With these directions solve the linearization of (AZ3) in its six **own** variables, keeping neighboring inputs fixed at zero. This gives corrections for each three-letter neighborhood. Add the two incident corrections at a turn, extending the center table to four letters. Twice re-center by taking the midrange of these corrections over the additional free neighbor at either end, recomputing directions. Repeat the extension to obtain six-letter centers and recompute directions. These operations use a fixed 144-bit predictor and do not certify any trajectory. The mass ratios in the guesses are sufficient, since a common mass multiplier drops out of $`p,\beta_i,k_i`$ after the normalization of (AW2). The proof test itself uses the specified physical masses.

## Checking a local return

The checker evaluates the actual formulas for the section, retaining affine dependence on all six complex inputs. For a scalar real center $`c`$, linear part $`L`$ and remainder of modulus at most $`e`$, write $`d=\|L\|_1+e`$. Product errors are bounded as in the rotation test of Theorem BC, by the two center times error terms and the product of the full deviations. For a reciprocal with $`|c|>d`$ and a square root with $`c>d`$ respectively use

```math
   e_{\rm inv}\le \frac{e+d^2/(|c|-d)}{|c|^2},\qquad
   e_{\rm root}\le\frac{e+(d/(\sqrt c+\sqrt{c-d}))^2}{2\sqrt c}.
```

The first follows from the exact reciprocal expansion. The second follows by squaring the increment and using the real-part bound for the principal square root. These formulas apply with interval center bounds. The starting $`a`$ is checked strictly between zero and $`1/2`$. All six-by-six changes are checked invertible. The lower bound on each half length after all changes must be positive.

For each central time $`T`$ integrate by the signed residual construction of Theorem AY, equivalently (BA11), with all six complex input columns. The step partition has $`\lceil T/\Delta\rceil`$ equal cells. The principal grid uses $`148`$ fractional bits, $`\Delta=1/9`$ and degrees $`(19,10)`$ for predictor and transport. The refinement uses $`184`$ fractional bits, $`\Delta=1/11`$ and degrees $`(21,12)`$. In both cases each tube in (BA11) has components below $`2^{-8}`$. To test observations on a cell, bound the real predictor by interval Horner evaluation on $`[0,1]`$ and enlarge each coordinate by the tube.

At the end include the complex time variation of (AZ2). Let $`d_T`$ be the sum of the absolute coefficients of the time row. Use the Picard test of Theorem AW, on the box given by the affine deviations plus errors at the terminal point, enlarged by $`3d_T`$ in each coordinate. Require the speed components to be strictly below three in modulus, and the Jacobian infinity norm times $`d_T`$ to be less than one. Two further integrations of the absolute field bounds tighten the radii. Use the field at the central state times the affine time variation in the linear part, and the bound on its variation over the time box times $`d_T`$ in the remainder. Include the uncertainty of the central field evaluation. The hypothesized boxes thus enclose every point of the real extensions, including negative time corrections.

On each time cell and on the extension box require $`n_3>0`$ or $`w_3<0`$. Require $`w_3<0`$ on the extension and a strictly largest gap there, with the assigned body in the middle. At any matched zero this certifies a unique crossing. On every cell through the last possible $`a\le1/2`$ require $`v>0`$ or $`v'>0`$, and check $`a>1/2`$ on the extension. These tests isolate the small turn. Indeed if $`v`$ first returned to zero on this prefix its derivative could not be strictly positive. Before the end of the prefix, $`a`$ therefore stays above its initial lower bound. Thereafter $`a>1/2`$. Positive real $`a`$ and $`d_i`$ are also guaranteed by the physical lift and the equations. Use $`R=a^2`$ and $`r_{ik}=R/d_{ik}`$. The last ratio in (AZ1) is bounded below on each cell by bounding $`(v^2+w\cdot w/4)/(2V)`$ with interval squares. The final component of the flow gives the physical time including the extension.

Let $`\Phi_i`$ be (AZ3) and group the six inputs belonging to the current letter as $`\xi_i`$, the adjacent triples from the two neighboring letters as $`\zeta_i`$. Compute

```math
 \Phi_i=c_i+D_i\xi_i+E_i\zeta_i+\mathcal E_i,\qquad
                 |\mathcal E_i|\le e_i
```

with rational centers and outward errors, including the products in the tangential speed test. Use exact elimination for $`D_i^{-1}`$. The maximum row of

```math
       |D_i^{-1}c_i|+|D_i^{-1}E_i|\,\mathbf1+|D_i^{-1}|e_i          \tag{AZ4}
```

is **strictly below $`.55`$**. This check covers $`2\cdot3^6=1458`$ half integrations and $`2\cdot3^7=4374`$ signed neighborhoods for each model. On the principal grid the largest bounds are below $`.471`$ and $`.541`$, respectively. No cycle length is specified in this check.

## Why the local tests suffice

Use the simultaneous update $`\mathcal F_i=\xi_i-D_i^{-1}\Phi_i`$. Equation (AZ4) shows that every output coordinate maps a complex unit polydisk inside the disk of radius $`\sigma=.55`$. To get strict contraction even at this radius, give each real coordinate the distance $`|\mathop{\mathrm{arctanh}}\nolimits x-\mathop{\mathrm{arctanh}}\nolimits y|`$ and use the maximum distance.

Here is the differential estimate. Fix a real input $`x`$ and a real direction $`v`$ with $`|v_j|\le1-x_j^2`$. Use the disk

```math
              z_j(\lambda)=\frac{x_j+\lambda b_j}{1+x_j\lambda b_j},
              \qquad b_j=v_j/(1-x_j^2).
```

For any scalar output $`f`$ the function $`f(z(\lambda))/\sigma`$ maps the unit disk into itself. The Schwarz lemma after a disk automorphism at its value at zero yields

```math
          |Df(x)v|\le \sigma(1-f(x)^2/\sigma^2)
                            \le \sigma(1-f(x)^2).
```

This gives the stated contraction by integrating along straight lines in the $`\mathop{\mathrm{arctanh}}\nolimits`$ coordinates. Only the three incident sites are differentiated. The closed product of real intervals $`[-\sigma,\sigma]`$ with the supremum distance is complete. Thus the simultaneous map has a unique fixed point for the prescribed list and sign. Any other zero in the original boxes would already be in that smaller product.

Iteration from zero converges uniformly. Each iterate at one site uses one additional site in each direction besides the fixed three-letter range on each side needed to select boxes. This proves continuity in the record. Conversely the ordinary orbit and the small-turn and contact tests recover the sign and all letters from the section point. Hence there is a conjugacy, by compactness. Even cyclic lists give the asserted returns. The lower bound on elapsed time gives completeness in both directions.

For hyperbolicity, the fixed-point differential satisfies the same strict bound with coordinate divisors $`1-x_j^2`$ lying in $`[1-\sigma^2,1]`$. The Neumann series therefore has exponentially decaying columns in the ordinary supremum norm. Reindex the triples by turns and apply the invertible changes (AZ2), restoring the four section data and the two independent half lengths at each turn. Eliminate the two contact times in (AZ3) using $`w_3\ne0`$. This gives the linearized return difference equation of Theorem AW by the same bounded local row operations. The impulse construction there yields the invariant splitting with uniform exponential estimates. All bounds on the finitely many complex domains are strict and persist by continuity, including the physical separation bounds with an arbitrarily small relaxation. $`\square`$

Run [the checker](../../checks/research/verify_word_boxes.py) and the [box calculations](../../checks/src/word_boxes.py) with assertions enabled.

    python3 checks/research/verify_word_boxes.py --refine

Each model is reconstructed from its nine guesses. A digest of the generated proposal table is printed for reproducibility. An incomplete table, singular directions, an invalid time, a missing width and a wrong middle label are tested as negative controls. The digest and these tests are supplementary to the interval proof.
