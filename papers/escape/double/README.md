# Doubling at a rational launch

For the [rational spatial escape](../launch/README.md), the two dates
**$t$ and $2t$ with origin exactly at launch** have no extra polynomial
relation, even with physical time included as a variable.

Take $G=1$ and these data at zero:

| Mass | Position | Velocity |
| ---: | --- | --- |
| 1 | $(-1,-2,0)$ | $(-10,-20,-15)$ |
| 2 | $(2,-2,0)$ | $(20,-20,-15)$ |
| 3 | $(-1,2,0)$ | $(-10,20,15)$ |

Let $J$ consist of the ordinary centered states of energy $148343/60$
and angular momentum $(180,90,0)$. For **every** real polynomial $F$
and any ordinary motion $X$ through the table,

```math
F(t,X(t),X(2t))=0\text{ near }0
\quad\Longleftrightarrow\quad
F(s,U,V)=0\quad\text{for every }(s,U,V)\in\mathbb R\times J\times J .
```

Use all eighteen Cartesian components per state, or additionally the
three positive distances and their reciprocals. The comparison allows
the two states to vary independently, including equal states. It does
not impose a time-of-flight condition.

* [Doubling.cartesian, Doubling.positive and Doubling.realized](DoubleFinal.lean)
  give the two equivalences and an all-future determining motion chosen
  before the polynomials. In [the coordinates](DoubleCartesian.lean)
  `none` is time; the two slots have indices 0 and 1. `false` selects
  position or length, `true` velocity or reciprocal length.
* [DoubleLocal.exact_ideal](DoubleLocal.lean) gives the same statement in
  the `Sampled.Poly 2` ring of [Several Dates](../../../albouy/problem3/dates).
* [DoubleAudit](DoubleAudit.lean) restates the numerical inputs, both
  observations and the conclusion independently.

The countable exceptional set of fixed origins in Several Dates could
contain zero. Here the proof uses the asymptotics of this one escape,
without choosing a typical origin. The result concerns identities on
an interval. It does not assert independence of the values at a
particular numerical time or give a method to compute the later state.

## Proof guide

1. **Separate the two copies.** A second [impulse bound](DoubleImpulse.lean)
   controls the change in each edge speed by $1/9$. The three terminal
   speeds therefore lie in $[29.875,30.125]$, $[58.18,58.44]$ and
   $[49.875,50.125]$. For each cyclic velocity edge $v_i$, write its
   acceleration at the velocity triangle as
   $A_i(v)=\alpha_i v_i+a_i J_0v_i$, where $J_0$ is the oriented quarter
   turn. [DoubleBands](DoubleBands.lean) separates the six absolute
   heights $|a_i|/d$ for $d=1,2$. Thus the six radicals
   $\sqrt{(ds+\alpha_i)^2+a_i^2}$ have separate sign changes over the
   same clock field, by [DoubleFlips](DoubleFlips.lean).

2. **Keep one offset.** At entry time $4/r$ the elapsed chart argument
   is $rT-4$ at absolute time $T$. [DoubleEntry](DoubleEntry.lean) and
   [DoubleUnits](DoubleUnits.lean) restore the intercept as
   $b/r-\log(r)A(v)$. In the variables $(x,y)=(1/T,\log(T)/T)$, the
   second date uses $(x/2,(y+x\log 2)/2)$. After clearing powers of $x$,
   [DoubleShear](DoubleShear.lean) applies the logarithmic identity
   theorem of [Escape](../Escape.tex) once to the whole polynomial.
   Substitution of $(\lambda/s,(\lambda\log s-1)/s)$ gives one common
   offset and scale for both slots. The order is large $s$, then small
   positive $\lambda$ depending on $s$.

3. **Rule out a common variation.** Pair characters isolate each slot
   but leave a possible common change $k$ of inverse height within it.
   [DoubleResidue](DoubleResidue.lean) first forces the three changes
   equal by a cubic coefficient test. [DoubleHermite](DoubleHermite.lean)
   and [DoubleGeometry](DoubleGeometry.lean) then force, for distinct
   cyclic indices $i,j,l$ and $p_i=a_i|v_i|^2$,

   ```math
   z_i n_j+z_j n_i=-k\,a_i a_j(p_l-p_i-p_j).
   ```

   The three weights multiplying $-k$ are positive. Here $z$ is the
   nonzero real normal displacement and $n$ a test vector, both with
   zero sum. Multiply the three equations by $z_l^2$ and sum. The left
   side vanishes and the real multiplier of $-k$ is positive. This
   [eliminates $k$ and $n$](DoubleSign.lean) even when the unknown
   coefficients lie in an extension field.

4. **Count the independent readings.** [DoubleFree](DoubleFree.lean)
   uses finite Galois descent over the full field of differential
   constants. The mixed characters eliminate five velocity responses
   per date; the single characters eliminate five differences of the
   six intercept projections. [DoublePanel](DoublePanel.lean) proves
   independence of the resulting fifteen functions over the clock.
   [DoubleScale](DoubleScale.lean) adds the clock and one coordinate
   tending to zero. [DoubleCode](DoubleCode.lean) represents all
   seventeen tests by polynomials in the physical observations.

5. **Compare ideals.** The free-clock product ideal is
   [prime](DoubleProduct.lean). A transcendence basis chosen among
   the input letters has at most $1+8+8$ members, using the height-four
   shell separately in each block. A strict extra equation on the
   motion would give an eighteenth independent element on the product
   by `Radial.lift` ([DoubleDimension](DoubleDimension.lean)).
   [DoubleOrbit](DoubleOrbit.lean) and [DoubleLocal](DoubleLocal.lean)
   use analyticity and ordinary uniqueness to return to any germ
   through the input.

## Reproduce

Follow the [launch instructions](../launch/README.md#reproduce), retaining
the absolute Escape and Several Dates output paths and the fresh
`papers/escape/.work/outward.XXXXXXXX` directory made by `launch/check.sh`.
Then, from `papers/escape`:

```sh
launch=/absolute/path/to/the/outward.directory
lake env bash double/check.sh "$base" "$dates" "$launch"
```

The script builds in a new directory with warnings as errors, checks
the contracts, audits the axiom dependencies of every declaration in
the 33 proof modules, and runs `leanchecker --fresh` on `DoubleAudit`.
