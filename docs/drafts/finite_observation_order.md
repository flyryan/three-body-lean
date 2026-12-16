# When two size records agree

[Subject index](README.md#background-for-the-size-calculations) · [Reader’s guide](../SizeRecords.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The [Lean theorem](../FiniteRecord.md) establishes the existence of a uniform finite order, even across binary collisions. The smaller numerical bounds and regularity conditions below require separate review.

Fix positive masses and gravity. Write $`h_j=I^{(j)}`$, with the time
origin at the two initial states being compared. The states may have
independently prescribed energies and angular momenta.

For any two collision-free planar states, equality of $`h_0,\ldots,h_R`$
with $`R=25\,071\,873\,032\,702\,951\,424`$ forces equality of their
analytic inertia histories. For any two collision-free spatial states the
same holds with $`R=3\,819\,848\,403\,999\,475\,974\,786\,177\,024`$.
Equality holds throughout the connected common classical interval, by the
analytic identity theorem. The numerical bounds follow from the intrinsic
dimensions of the conserved-quantity leaves and a polar degree count. They
are still far beyond practical jet computation.

The regular part of the history comparison has a separate smaller bound.
For each fixed mass triple and gravity, there is an explicit-in-principle
algebraic open set of observation values on which order at most seven in the
plane and nine in space determines the history. The condition is the
nonvanishing of the derivative of a scalar eliminating polynomial with
respect to its last derivative variable. On regular fixed-invariant
components of full observation rank the corresponding orders are five and
seven. These statements concern equality of histories, including when
several states realize the same history.

## A multiplicity bound on a smooth algebraic germ

Let $`W`$ be the complex smooth germ at $`p`$ cut out in $`\mathbb C^D`$
by $`c`$ polynomials with independent differentials and positive degree
bounds $`e_1,\ldots,e_c`$. Put $`n=D-c`$. Suppose a polynomial field $`V`$
of degree at most $`\delta`$ is tangent to $`W`$ and $`V(p)\ne0`$. Let $`P`$
be a polynomial of degree at most $`b`$, and assume its order on the orbit
through $`p`$ is finite. Set

```math
 d=\max(b,n-1),\qquad d_j=d+j(\delta-1),\qquad
 \mathcal D_r=(e_1,\ldots,e_c,d_0,\ldots,d_{r-1}).
```

For any list $`\mathcal D=(D_1,\ldots,D_s)`$, let
$`H_q(\mathcal D-1)`$ denote the complete homogeneous symmetric polynomial
of degree $`q`$ in $`D_1-1,\ldots,D_s-1`$, with $`H_0=1`$. Then the order
is at most

```math
 B=\sum_{r=1}^n\left(\prod_{D\in\mathcal D_r}D\right)
                \sum_{\substack{0\le q\le n-r\\q\;\mathrm{even}}}
                  H_q(\mathcal D_r-1).\tag{1}
```

Choose an ambient linear form $`\ell`$ with $`V\ell(p)\ne0`$, and deform
$`P`$ to $`P_\epsilon=P+\epsilon\sum_{i=0}^{n-1}a_i\ell^i`$ with generic
coefficients. Apply the analytic multiplicity identity and smoothing lemma
in local holomorphic coordinates of $`W`$. For small generic
$`\epsilon\ne0`$, the local sets defined by the first $`r`$ equations
$`P_\epsilon=V P_\epsilon=\cdots=V^{r-1}P_\epsilon=0`$ are effectively
smooth of dimension $`n-r`$ inside $`W`$ for $`1\le r\le n`$, and empty
for $`r>n`$. The finite order is the sum of their local Milnor-fiber Euler
characteristics. [Binyamini, Theorem 3 and Lemma 14](https://arxiv.org/pdf/1406.1858).

Use the ambient embedding to count cells in each Milnor fiber. For the
$`r`$th fiber, the number of $`q`$-cells is the local count of critical
points of a generic linear form after slicing by $`n-r-q`$ preceding
linear forms. Generic centered slices are transverse on the nearby
smooth fibers, so the restricted constraints retain independent
differentials. The ambient polynomial system for this sliced variety has
$`c+r`$ constraints with degree list bounded by $`\mathcal D_r`$, in an
affine space of dimension $`c+r+q`$. The constraints have independent
differentials at every critical point being counted. Its local critical
points are isolated. [Binyamini, Theorem 2 and Proposition 12](https://arxiv.org/pdf/1406.1858).

For each such point the Lagrange multiplier is unique, and the multiplier
and point together give an isolated zero of the square Lagrange system.
The number of these isolated zeros is bounded by the generic critical
count for polynomial constraints of the specified degrees and an affine
linear objective. Indeed, any finite collection of isolated zeros persists
with positive multiplicities under small generic perturbations of the
coefficients, in disjoint neighborhoods. The generic count is
$`\prod_{D\in\mathcal D_r}D\,H_q(\mathcal D_r-1)`$. This argument also
handles a sliced system with other, nonisolated solutions outside the
local neighborhoods. When $`q=0`$ the same bound is ordinary Bézout.
Adding the even-dimensional cell counts bounds the sum of Euler
characteristics and proves (1). [Nie and Ranestad, Theorem 2.2](https://arxiv.org/pdf/0802.1233).

## Planar and spatial leaves

Use relative positions $`x=q_2-q_1`$, $`y=q_3-q_1`$ and velocities
$`u=\dot x`$, $`v=\dot y`$. The three position and velocity pairs are
$`(x,u),(y,v),(y-x,v-u)`$. The weights are $`m_1m_2,m_1m_3,m_2m_3`$,
and $`M=m_1+m_2+m_3`$. Energy is
$`E=T-G\sum_i w_i s_i`$, where $`s_i`$ is the reciprocal pair distance
and $`T`$ the kinetic energy in the center-of-mass frame.

**Planar gauge.** Choose the smoothly rotating section $`x=(r,0)`$,
$`r>0`$, and let $`y,u,v`$ represent the position and the *inertial*
velocities in that frame. The underlying section has seven coordinates
$`(r,y,u,v)`$. Adjoin $`s_1,s_2,s_3`$ and the lengths $`\rho_2,\rho_3`$
of the last two pairs. The reciprocal-distance sheet is locally cut out by
five quadratics

```math
 r s_1=1,\quad \rho_2^2=|y|^2,\quad \rho_3^2=|y-x|^2,\quad
 \rho_2s_2=1,\quad\rho_3s_3=1.
```

Their differentials in the five adjoined variables are independent on the
physical sheet. Let $`J`$ rotate planar vectors by $`90^\circ`$ and
$`\omega=s_1 u_2`$ be the angular rate of the section. The field has
$`r'=u_1`$, $`y'=v-\omega Jy`$, $`u'=a_x-\omega Ju`$,
$`v'=a_y-\omega Jv`$, where $`a_x,a_y`$ are the Newtonian accelerations
of the relative coordinates in the rotating frame. These accelerations are
linear in position with coefficients cubic in the $`s_i`$. For the three
pairwise dot products $`b_i`$ of the position and velocity pairs, take
$`s_i'=-s_i^3b_i`$ and $`\rho_i'=s_i b_i`$ for $`i=2,3`$. The rotation
terms cancel from the length derivatives. The constraint sheet is
invariant and the field has degree at most five. The inertia has degree at
most two.

On this section $`E`$ and signed angular momentum $`L`$ have degree at
most two. At independent differentials their level gives a smooth germ of
dimension five and total constraint degree list
$`\mathbf e_{\rm P}=(2,2,2,2,2,2,2)`$. If their differentials are dependent,
then $`dE=\alpha\,dL`$ on the translation-reduced planar state space.
Indeed $`dL\ne0`$ since at a collision-free point its derivative in the
velocities is nonzero, and invariance makes the section and Cartesian
relations equivalent. By Hamilton's equations the state is a relative
equilibrium generated by planar rotation, so its inertia history is
constant. In the product comparison this copy can be replaced by that
constant. The relative equilibrium argument also applies to collinear
phase data.

**Spatial phase rank three.** Use the ten entries of the phase Gram matrix
$`Q`$ of $`(x,y,u,v)`$ and the three reciprocals $`s_i`$. The three
reciprocal constraints are cubic $`s_i^2 q_i=1`$ with $`q_i`$ linear in
$`Q`$. The degree-four equation $`\det Q=0`$ is smooth where the Gram
rank is three. The Gram field and the reciprocal derivatives are those in
Section 3 of the manuscript and have degrees at most four. The inertia is
linear. Energy is of degree at most one on this lift and $`|L|^2`$ is of
degree at most two. With both invariant levels, the constraint degree list
is $`\mathbf e_{\rm S}=(3,3,3,4,1,2)`$.

The gradients of $`E`$ and $`|L|^2`$ are independent at every physical
phase-rank-three point. To see why, use mass-normalized Jacobi coordinates,
where $`L=x_J\times u_J+y_J\times v_J`$. If $`L=0`$ and $`x_J,y_J`$
span a plane, projection of $`L`$ into the plane forces both velocity
components normal to it to vanish. If the positions are collinear, the
weighted relation between the two transverse velocity components forces
those components to be linearly dependent. Both cases have phase rank at
most two. Thus at phase rank three $`|L|>0`$. Its squared norm has nonzero
differential by scaling velocities, and $`dE\ne0`$ by scaling positions.
A dependence $`dE=\alpha\,d|L|^2`$ would make the trajectory a relative
equilibrium, since the Hamiltonian vector field of $`|L|^2`$ generates
rotation about the conserved axis $`L`$ at this state. The angular rate
would be nonzero. The projections $`c_i`$ of the three positions on the
rotation axis are constant, with zero acceleration. Multiply their
Newton equations by $`m_i c_i`$ and sum. The resulting sum is
$`-G\sum_{i<j}m_i m_j(c_i-c_j)^2/r_{ij}^3=0`$. The three projections are
therefore equal and vanish in the center-of-mass frame. Positions and
velocities lie in the plane perpendicular to $`L`$, a contradiction.
The Cartesian-to-Gram map is a submersion onto the rank-three Gram stratum,
so the gradient independence holds on the Gram sheet. The six constraints
are therefore independent and define a smooth germ of dimension seven.

These invariant levels also define holomorphically invariant germs. For
example, the Gram congruence evolution preserves rank, and the conserved
quantities and reciprocal equations are preserved on each physical sheet.
Their tangency identity extends from the physical real neighborhood to its
smooth complexification by analyticity. A spatial phase-rank-one or
phase-rank-two state stays within a fixed plane containing its initial
positions and velocities by uniqueness of Newton's equations. It can be
represented by the planar gauge.

## Exact upper bounds by comparison type

For two states, take the product of the two smooth germs and the product
field, and use $`P=I_1-I_2`$. Replace a planar relative equilibrium by its
constant observation and omit its coordinates. When the product field
vanishes at the initial point the histories are constant. In the other
cases $`P`$ has degree at most two, and a nonidentical history difference
is subject to (1). The types P and S denote the five- and seven-dimensional
leaves above. Exact evaluations of (1) are

| Comparison | $`n`$ | Field degree | Upper bound on finite order |
|--------------|----:|----------:|------------------------------------------:|
| P and constant | 5 | 5 | 41,666,048 |
| S and constant | 7 | 4 | 138,897,340,704 |
| P and P | 10 | 5 | 25,071,873,032,702,951,424 |
| P and S | 12 | 5 | 695,387,474,666,581,761,478,656 |
| S and S | 14 | 4 | 3,819,848,403,999,475,974,786,177,024 |

The following integer recurrence reproduces all five entries.

```python
from math import prod

planar = (2,) * 7
spatial = (3, 3, 3, 4, 1, 2)

def multiplicity_bound(n, field_degree, constraint_degrees):
    bound = 0
    for r in range(1, n + 1):
        derivatives = tuple(n - 1 + j * (field_degree - 1) for j in range(r))
        degrees = constraint_degrees + derivatives
        homogeneous = [1] + [0] * (n - r)
        for degree in degrees:
            for q in range(1, len(homogeneous)):
                homogeneous[q] += (degree - 1) * homogeneous[q - 1]
        bound += prod(degrees) * sum(homogeneous[::2])
    return bound
```

Matching all derivative orders $`0\le j\le R`$ would force any
nonidentical difference to have a zero of order at least $`R+1`$.
This rules out a finite order and proves the universal claims. The fixed-invariant reconstruction theorems can use this sharper bound in place of a universal history equality order.

## Order at the regular values of an algebraic observation relation

Let $`W`$ be an irreducible algebraic state space of dimension $`n`$, or
the irreducible Zariski closure of an analytic state sheet, with a tangent
algebraic field and the rational observations $`h_j=V^jI`$ defined near
the states of interest. The argument works on a single such space at a
time. Let $`r\le n`$ be the first index with an algebraic relation between
$`h_r`$ and $`h_0,\ldots,h_{r-1}`$. Over the field generated by the previous
observations, take the minimal polynomial of $`h_r`$ and clear denominators.
By characteristic zero its resulting polynomial $`A`$ has
$`\partial_{y_r}A(h_0,\ldots,h_r)\ne0`$ as a rational function on $`W`$.
If $`r=0`$, the observation is constant on the sheet and comparison reduces
to equality of initial inertia.

Suppose $`r>0`$ and that two actual observations on this sheet agree
through order $`r`$ at a value where the derivative $`\partial_{y_r}A`$
is nonzero. Both histories satisfy $`A(I,I',\ldots,I^{(r)})=0`$, and the
implicit function theorem solves this relation locally for $`I^{(r)}`$
as the same analytic function of the lower derivatives. Uniqueness for the
resulting first-order system of dimension $`r`$ proves equality of the two
history germs. This criterion concerns the separant on the projected
observation value. Immersion of the lower-order observation map at an
individual state does not by itself certify that condition.

For the full real planar gauge, or full real spatial Cartesian phase
space mapped into its Gram lift, the collision-free state sheet is
connected. Its Zariski closure is irreducible because evaluation of
polynomials into the real analytic functions on a connected manifold has
prime kernel. The closure has dimension at most seven planarly because the
extra lengths and reciprocals are algebraic over seven section coordinates.
It has dimension at most nine spatially because the Gram matrix obeys
$`\det Q=0`$ and the reciprocals are algebraic over the Gram coordinates on
the open set of nonzero pair distances. Nonvanishing of the separant thus
holds on an open dense set of the physical states for every fixed positive
mass triple and gravity. These are upper bounds for the order on this set.

An irreducible fixed-invariant component with a full-rank jet
$`(h_0,\ldots,h_{n-1})`$ at a regular state has $`r=n`$, by local
independence of those $`n`$ functions. This gives orders five and seven
respectively with the fixed-invariant rank certificates of the manuscript.
For comparisons across several such full-dimensional components in the
same jet space, take the square-free product of their distinct irreducible
relations. The nonvanishing derivative condition for this product excludes
intersections of distinct projected branches and remains generic on each
full-dimensional image. Components of lower dimension are handled by their
own relations, or by the universal bound when their traces are being
compared across exceptional values.

## Exact regular orders and a lower bound on the universal order

The unconditioned planar $`J_6=(h_0,\ldots,h_6)`$ and spatial $`J_8`$
have full rank on open dense sets for **every** positive mass triple and
physical gravity. This proves the generic separant orders above are
exactly seven and nine. It also gives lower bounds of six and eight for
the minimum universal order, for each fixed mass triple and gravity.

For the certificate, first use dimensionless gravity $`\varepsilon`$ and
let $`U=\sum_i w_i s_i`$ omit that coupling. At positive $`\varepsilon`$,
nonzero constant rescalings convert the rows of $`J_{n-1}`$ to those of

```math
 O_\varepsilon=\left(MI,\,MI'/2,\,MI''/2,
 D_\varepsilon U,\,\ldots,D_\varepsilon^{n-3} U\right),\qquad
 n=7\ \text{or}\ 9.
```

Here $`I''=4E+2\varepsilon U`$ and $`I^{(k+2)}=2\varepsilon D_\varepsilon^k U`$
for $`k\ge1`$. At $`\varepsilon=0`$, the first three observables are the
weighted sums of the pair quantities $`a_i=|x_i|^2`$,
$`b_i=x_i\cdot u_i`$, and $`c_i=|u_i|^2`$, respectively. The remaining rows
are weighted sums of the derivatives of
$`(a_i+2b_i t+c_it^2)^{-1/2}`$ at zero. The field at this coupling is free
motion, which makes these limiting coefficients exact.

Take relative positions $`x=(3,0)`$, $`y=(0,4)`$ in the plane and zero third
components in space, giving pair distances $`3,4,5`$. The planar velocities
are $`u=(-2,0)`$, $`v=(-1,-2)`$. On the columns
$`(x_1,y_1,y_2,u_1,u_2,v_1,v_2)`$ the determinant of
$`dO_0`$ is

```math
-\frac{438189444040227907}{699840000000000000000} w_1^2w_2^3w_3^2
-\frac{517318754169250717}{5400000000000000000000} w_1w_2^3w_3^3
-\frac{4933925337700808593}{13668750000000000000000}w_1^2w_2^2w_3^3.
```

The spatial velocities are $`u=(0,2,3)`$, $`v=(0,2,-1)`$. On the columns
$`(x_1,x_2,x_3,y_1,y_2,y_3,u_2,u_3,v_2)`$ the determinant is

```math
 -\frac{2409780220188738891652521133}{3401222400000000000000000}
 w_1^3w_2^3w_3^3.
```

All weights are positive. The coefficient table is reproduced by
`finite_observation_order_check.py`
using the binomial series, ordinary rational determinants and the
Cauchy–Binet identity. For fixed masses, continuity in $`\varepsilon`$
then gives a positive coupling with nonzero minor. For any physical
$`G>0`$, changing velocity by the factor $`\lambda=\sqrt{G/\varepsilon}`$
at fixed positions sends a solution $`q_\varepsilon(t)`$ to
$`q_G(t)=q_\varepsilon(\lambda t)`$ and multiplies $`h_j`$ by
$`\lambda^j`$. These invertible changes preserve the rank. The rank is
generic by the analytic identity theorem on the connected collision-free
phase domain, and rotation invariance bounds it by the corresponding
quotient dimension.

At each witness for positive physical gravity, $`J_{n-1}`$ is a
submersion. Its image contains a neighborhood of the witness jet, which
contains two jet values with identical entries through order $`n-2`$ and
different entries at order $`n-1`$. Their histories differ. Since
$`h_0,\ldots,h_{n-1}`$ are also algebraically independent, the first
algebraic dependence in the regular separant argument is precisely at
order $`n`$.
