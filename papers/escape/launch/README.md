# An algebraically determining spatial orbit with rational initial data

The [ordinary-arc paper](../../../albouy/problem3/ordinary/paper/source/Ordinary.tex#L505)
points out that a full-measure result alone cannot certify a single
rational launch. Here is one. It also works in the
[moving-origin test](../../../albouy/problem3/dates/README.md) for **every**
finite list of distinct real rates.

Take $G=1$ and the following centered data:

| Mass | Position | Velocity |
| ---: | --- | --- |
| 1 | $(-1,-2,0)$ | $(-10,-20,-15)$ |
| 2 | $(2,-2,0)$ | $(20,-20,-15)$ |
| 3 | $(-1,2,0)$ | $(-10,20,15)$ |

The energy is $148343/60$ and the angular momentum is $(180,90,0)$.
All three distances exceed $5(1+t)/2$ for $t\ge 0$. On **every** ordinary
arc through this launch, any polynomial equation of the observed state
holds on the whole centered spatial level with those conserved quantities.
This includes the physical distances and their reciprocals.

See [`Example.realized`](OutwardDates.lean), the
[exact arithmetic](OutwardExample.lean) and the
[independent statements](OutwardAudit.lean). No future velocities, orbit
samples or genericity assumptions are inputs.

## A sufficient test

Let $X,Y$ be the consecutive gaps and $U,V$ their initial rates. Use
$(X,U),(Y,V),(X+Y,U+V)$ as the three labelled edges. For positive
masses with sum $M$ and positive gravity $G$, choose $d,a>0$.

1. Require $3GM < ad^2$. On each edge some coordinate of the gap must
   exceed $d$ and the **same** coordinate of its rate must exceed $d+2a$.
2. Require three distinct squared lengths and $(X\times Y)\cdot V\ne0$.
3. Number components from zero. Require $U_0>a$, $V_1>a$ and

   ```math
   (|U_1|+a)(|V_0|+a)<(U_0-a)(V_1-a),\qquad
   \sum_{i=0}^2(|U_i|+a)^2<(V_1-a)^2 .
   ```

These strict tests define an [open set](OutwardOpen.lean) in the twelve
relative coordinates for each fixed choice of physical data and bounds.
For the table, use $d=5/2$, $a=3$. The outward coordinates are 0, 1, 1,
the triple product is 360, and the final comparisons are $99<999$ and
$1107<1369$. Testing rational inputs needs only rational arithmetic.

## Why it works

* [Bounds](OutwardBounds.lean). Up to a first deviation of $a$ in the
  six velocity components, each gap differs from free flight by at most
  $2at$ per component. The factor two covers the sum edge. Thus every
  distance exceeds $d(1+t)$. Each gap acceleration component is bounded
  by $3GM/(d^2(1+t)^2)$. Its integral up to the proposed exit is at most
  $a-a/(1+t)<a$, a contradiction.
* [Continuation](OutwardRay.lean). On any bounded time interval endpoints
  stay in a compact set separated from collisions. Use the main library's
  [compact continuation lemma](../../../ThreeBody/ContinueTime.lean)
  and uniqueness on overlaps to construct one ordinary motion on a
  neighborhood of the future ray.
* [Limit](OutwardLimit.lean). The impulse after time $s$ is at most
  $a/(1+s)$. The limiting consecutive velocities are in the closed sup
  norm box of radius $a$. The gaps divided by time converge to them.
  Step 3 keeps one minor nonzero and two limiting squared lengths unequal
  throughout the box.
* [Determining](OutwardLevel.lean). Apply [Escape, Theorem 1](../Statements.md).
  The launch triple product excludes the fixed-plane alternative.
  `Trace.exact_ideal` transfers the conclusion to any ordinary arc
  through the state.
* [Several dates](OutwardDates.lean). For dates $s+b_i t$ with both
  $s,t$ free, apply `FastOrigin.spatial` to that same arc. For any given
  countable family of lists of distinct **nonzero** rates, `Test.exceptions`
  also retains the countable set of possible bad fixed origins.
  This does not settle the two dates $t,2t$ with origin fixed at launch.

## Reproduce

From `papers/escape`, use the [pinned setup](../README.md#reproduce-the-proof).
The first 1,840 modules of this archive are the ordinary package in the
same order, so its verified output also supplies the prerequisites for
the [Several Dates replay](../../../albouy/problem3/dates/README.md#reproduction).
Use the absolute **New output at** directory from each run.

```sh
lake exe cache get
lake env bash verify.sh
base=/absolute/path/from/escape
lake env bash ../../albouy/problem3/dates/lean/verify.sh "$base"
dates=/absolute/path/from/dates
lake env bash launch/check.sh "$base" "$dates"
```

The last command builds four main-library continuation modules and the
extension in a fresh directory, checks axiom dependencies, and runs
`leanchecker --fresh` on `OutwardAudit`. It does not alter either archive.
