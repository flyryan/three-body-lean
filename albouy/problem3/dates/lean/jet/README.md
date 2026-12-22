# Several dates from one Cartesian coordinate

Measure only the third coordinate of the first body in the center-of-mass
frame. Write it as $y$ and record

```math
J(u)=(y(u),y'(u),\ldots,y^{(7)}(u)).
```

Derivatives are in **physical time**, taken before substituting the date.
Take masses $(1,2,3)$, $G=1$, energy $148343/60$ and angular momentum
$(180,90,0)$. The conclusions below also hold for all sufficiently
nearby energy and angular momentum values, keeping the masses, gravity
and viewing direction fixed.

* **One date.** An ordinary arc on the level is determining in the
  [Cartesian sense](../../../ordinary/README.md) if and only if no nonzero
  real polynomial vanishes identically on $J(u)$ throughout the arc.
* **Moving origin.** On such an arc, take any nonempty finite list of
  distinct real rates $b_i$, possibly including zero. There is no nonzero
  real polynomial identity in $s,t$ and the $8n$ readings $J(s+b_i t)$
  on the admissible dates. Conversely, passing this test for even one
  nonempty list forces the arc to be determining and the rates distinct.
  One arc exists that works for all lists.
* **Fixed origin.** Prescribe a countable collection of finite lists,
  each with distinct nonzero rates. There is a launch on the level
  such that on every ordinary arc through that state, with that date
  as origin, the increment and all $8n$ readings are algebraically
  independent for each list. Repeated and zero rates are impossible.

These statements concern identities of functions, not independence of
numbers at one date or a global reconstruction from eight measurements.
The fixed-origin existence proof does not select rational initial data.

## The rank certificate

Use two consecutive gaps $X,Y$ and their rates $U,V$. Add three variables
$R_e=60/|q_e|$ for edges $q_e=X,Y,X+Y$. Use the point

```
X = (  3, 0, 0)    U = ( 30, 0, 0)
Y = ( -3, 4, 0)    V = (-30,40,30)    R = (20,12,15).
```

The [15 outputs](JetTable.lean) are the three $R_e^2 |q_e|^2$, then
$360H$, $6L$, and $6(60^3)^j y^{(j)}$ for orders 0 through 7. Thus the
first seven target entries are `3600,3600,3600,890058,1080,540,0`.
The scale factors allow an integer calculation. For example the last
three field components for the scaled differentiation are
$-60 R_e^3(q_e\cdot\dot q_e)$.

[JetCircuit](JetCircuit.lean) proves the Taylor recurrence using the
product rule. [JetNewton](JetNewton.lean) identifies the
field with the ordinary package's derivation. [JetRank](JetRank.lean)
relates integer directional evaluation to the strict real differential.
[JetInverse](JetInverse.lean) supplies fifteen integer directions:
solve the Jacobian system for each unit vector and clear the denominators
of that column. Lean checks every product and nonzero scaling by kernel
reduction. No numerical determinant or external solver is trusted.

[JetSheet](JetSheet.lean) uses positivity to identify the three physical
reciprocals and checks both conserved quantities after centering.
[JetImage](JetImage.lean) applies the inverse function theorem. Keeping
the first seven outputs fixed leaves an open set of eight readings on
the **specified level**. The same argument allows nearby levels.

[JetPhysical](JetPhysical.lean) identifies the readings on ordinary
motions with `iteratedDeriv` and proves the product polynomial test.
[JetDates](JetDates.lean) substitutes them in the two
[Several Dates](../../README.md) tests. For the converse,
[JetCount](JetCount.lean) extends the prime-chain count to the distance
lift: adjoining roots and reciprocals is algebraic, so eight independent
phase readings leave height at most four. A proper subfamily of the
prime level would require at least five.

## Check

Start with the [independent statements](JetAudit.lean).
`Three.OneJet.rich` and `nearby` discharge the level hypotheses;
`Rich.iff_single`, `Rich.iff_windows`, `Rich.universal` and
`Rich.catalogue` give the conclusions.

From the repository root, use the [ordinary](../../../ordinary/README.md)
and [Several Dates](../../README.md#reproduction) verification scripts.
Supply the absolute `New output at` paths:

```sh
cd albouy/problem3/ordinary/lean
lake exe cache get
lake env bash verify.sh
base=/absolute/path/from/ordinary
lake env bash ../../dates/lean/verify.sh "$base"
dates=/absolute/path/from/dates
lake env bash ../../dates/lean/jet/check.sh "$base" "$dates"
```

The final command builds just the extension in a fresh directory, checks
the contracts and axiom dependencies, and replays `JetAudit` with
`leanchecker --fresh`. The proof uses the published modules directly.
