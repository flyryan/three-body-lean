# The first time three equal masses line up

[Project](../README.md) · [Source of the question](References.md) · [Run the checks](Verification.md) · [When the bodies start at rest](BrakeMap.md)

Start three equal masses at one point and let them move apart under Newtonian gravity at zero energy. Watch only the shape of their triangle. Keep the labels and discard its size, position and overall rotation. When the three bodies first line up, record where the middle body sits between the other two. A two-body collision is allowed at that instant.

**Every changing triangle in this class reaches a first alignment in finite time. Every prescribed alignment is reached by exactly one earlier shape history.** There is also exactly one history and one normalized time for every triangle shape between the pole and the boundary. A history retains the labels and chooses a single starting hemisphere.

These statements address the geometry in [Hsiang and Straume, Conjecture 50, p. 71](https://arxiv.org/pdf/math-ph/0608060#page=71). We work with the image of the shape curve, using physical time. We do not assume a parameterization by initial longitude or an analytic expansion at collision.

The [question of prescribing every lineup](LineupSequences.md) concerns a different family of motions that avoid collision. Those arguments are still drafts.

## From measurements to shapes

The [physical statement](../ThreeBody/PhysicalAlignment.lean#L23) uses three position vectors and three velocity vectors. The [initial conditions and equations](../ThreeBody/Eject.lean#L21) allow any positive common mass and any positive gravitational constant. The kinetic energy is measured in the center-of-mass frame. Only the interior of the trajectory is required to be noncollinear. At first contact the positions have limits and the speeds can diverge.

Write $`A,B,C`$ for the squared distances of pairs $`12,23,13`$ in that order. Let $`S=A+B+C`$. For $`S>0`$ the two [coordinates of a labeled shape](../ThreeBody/MeasuredShape.lean#L26) are

```math
\left(\frac{3C}{2S},\frac{\sqrt{3}(B-A)}{2S}\right).
```

[`Uniform.shape_iff`](../ThreeBody/MeasuredShape.lean#L49) says that two such observations agree exactly when all three squared distances have the same ratios. [`Uniform.pole_iff`](../ThreeBody/MeasuredShape.lean#L62) identifies the equilateral triangle. [`Uniform.same_pairs`](../ThreeBody/BinaryLineup.lean#L41) also works when one distance is zero and identifies which pair coincides.

A [lineup](../ThreeBody/Eject.lean#L31) allows either gap to vanish or the two gaps to cancel. In the plane and in space, [`Uniform.planar_line`](../ThreeBody/PhysicalLineup.lean#L73) and [`Uniform.spatial_line`](../ThreeBody/PhysicalLineup.lean#L77) give exactly one history for every prescribed lineup with $`S>0`$. For example, take $`q_1=q_2`$ and $`q_3`$ anywhere else. The theorem allows that endpoint. [`Uniform.planar_binary`](../ThreeBody/BinaryLineup.lean#L55) and [`Uniform.spatial_binary`](../ThreeBody/BinaryLineup.lean#L58) explicitly include all three choices of pair. [`Uniform.Alignment.cross`](../ThreeBody/PhysicalLineup.lean#L83) compares any two histories at any positive fractions of their journeys, up to and including their first lineups.

## How the equations match

The [equivalence theorem](../ThreeBody/RestoreEjection.lean#L73) checks that these physical histories are precisely the ones in the normalized proof below. First set the mass to one and the gravitational constant to $`1/\sqrt{2}`$. The [acceleration](../ThreeBody/EqualFrame.lean#L61) and [energy](../ThreeBody/EqualFrame.lean#L69) match after the change of coordinates. [`Uniform.view_project`](../ThreeBody/MeasuredShape.lean#L112) proves the distance formula above is exactly the normalized Gram formula.

For common mass $`m`$ and gravitational constant $`G`$, multiply time by $`\sqrt{\sqrt{2}Gm}`$ to obtain normalized time. [`Uniform.Eject.normalize`](../ThreeBody/Eject.lean#L77) and [`Uniform.Eject.denormalize`](../ThreeBody/Eject.lean#L84) check the equations and energy under this change. Fractions of elapsed time are unchanged. [`Uniform.Eject.first`](../ThreeBody/PhysicalFirst.lean#L51) extends a given physical segment to first alignment while preserving the original positions on the closed segment and the velocities throughout its interior, even for a moving center of mass.

The two physical versions are [`Uniform.planar`](../ThreeBody/PhysicalAlignment.lean#L44) and [`Uniform.spatial`](../ThreeBody/PhysicalAlignment.lean#L47). The full disk correspondences are [`Uniform.planar_disk`](../ThreeBody/PhysicalAlignment.lean#L66) and [`Uniform.spatial_disk`](../ThreeBody/PhysicalAlignment.lean#L70).

## Statements in the normalized proof

Start with [`Shapes.Conjecture50`](../ThreeBody/Conjecture50.lean). Its five fields are finite first alignment, continuity and endpoint conditions for each arc, unique coverage of the boundary, nonintersection, and unique coverage of the punctured interior. The theorems `Shapes.planar` and `Shapes.spatial` have no hypotheses. They assert these properties for the families of solutions in the definitions, with the mass, sign and energy conventions described below.

[`Shapes.History`](../ThreeBody/History.lean) requires a single actual Newtonian solution for the entire curve. The parameter $`u`$ runs from 0 to 1 and represents physical time divided by the time of first alignment. The value at zero is defined to be the pole and justified by the shape limit. The function is extended constantly outside this interval just to make equality of functions unambiguous. No second crossing or physical continuation is encoded.

* [`Motion` and `Unaligned`](../ThreeBody/Ejection.lean) specify the equations on the open interval. The columns start at zero, have continuous positions at both ends and are independent in the interior. Endpoint velocities are unrestricted. The zero-energy equation is pointwise in the interior.
* [`Motion.first_hit`](../ThreeBody/First.lean) takes any such equal-mass segment with one nonequilateral interior observation. It constructs an extension to its first collinear configuration in finite physical time, with an explicit upper bound. The extension agrees with the given motion throughout the open segment and with its two terminal **positions**.
* [`Motion.shape_limit` and `FirstHit.latitude`](../ThreeBody/Arc.lean) give the equilateral limit and exactly one visit to each intermediate latitude.
* [`Motion.history`](../ThreeBody/Similarity.lean) applies even beyond equal masses in the stated normalized model. When two full-rank prefixes end in similar configurations, the clock ratio is fixed by the size ratio. All earlier pair lengths agree up to that same scale.
* [`FirstHit.meet_end` and `FirstHit.meet_inside`](../ThreeBody/Arc.lean) state the implications for equal masses directly in shape coordinates. Equal boundary shapes give identical earlier shapes at equal fractions of the total duration. Any common interior shape gives the same final shape. [`FirstHit.simple`](../ThreeBody/Shapes.lean) excludes self-intersections.

* [`Variational.BasisPair.hit`](../ThreeBody/Boundary.lean) constructs a motion to every prescribed nonzero collinear endpoint. [`Shapes.unique_alignment` and `Shapes.unique_interior`](../ThreeBody/History.lean) address the entire boundary and punctured interior. The [existence argument](Existence.md) explains the two limits that make this possible.

The common pole at the initial collision is excluded when discussing intersections. A solution that stays equilateral forever has no first alignment. A motion that stays on a line belongs to another family.

## Coordinates

Write $`X=(x,y)`$ for the two mass-normalized Jacobi columns. In the equal-mass units used in the code,

```math
V(X)=\frac{1}{\lVert x+\sqrt3\,y\rVert}
+\frac{1}{\lVert x-\sqrt3\,y\rVert}
+\frac{1}{2\lVert x\rVert}.
```

These are the conventions of [`Euler.symmetric`](../ThreeBody/Parabolic.lean) at $`m=1`$ and $`g=1`$. Each of the three linear combinations represents a specified pair. The time unit sets the gravitational coupling to $`G=1/\sqrt{2}`$.

Let $`I=\lVert X\rVert^2`$, the squared norm summed over the two columns. The Gram matrix $`X^\top X/I`$ has trace one. The entries $`(\lVert x\rVert^2/I,\langle x,y\rangle/I)`$ form a disk centered at $`(1/2,0)`$ of radius $`1/2`$. The two possible orientations of a planar triangle give two copies of this disk, meeting on their boundary. Fix one copy. The Lean coordinates record the disk and forget the sign. Within one open hemisphere the sign is fixed. A reflection exchanges the two hemispheres.

The quantity $`\zeta=4\det(X^\top X)/I^2`$ is one at the center and zero on the boundary. The identity in [`shape_identity`](../ThreeBody/Arc.lean) gives squared distance to the center as $`(1-\zeta)/4`$. Two reflections suffice to carry one pair of columns to another with the same Gram matrix, even at rank one.

## Why the clocks must agree

For this part allow $`V(X)=\sum_i c_i/\lVert Xb_i\rVert`$ with positive weights and $`b_i=(1,z_i)^\top`$. Put

```math
L_X=\sum_i\frac{c_i b_i b_i^\top}{\lVert Xb_i\rVert^3},\qquad
D_X=\langle X,X'\rangle .
```

Newton's equation is $`X''=-XL_X`$, and zero energy means $`\lVert X'\rVert^2=2V(X)`$. Thus $`I'=2D_X`$ and $`D_X'=V(X)>0`$. Integrating a square, or applying the mean value theorem to a supporting linear function, gives

```math
\lVert X(b)-X(a)\rVert^2\le 2(b-a)\big(D_X(b)-D_X(a)\big).
```

The virial $`D_X`$ tends to zero at the initial collision. Indeed, it is positive and increasing. If its initial limit is $`d`$, the chord bound gives $`I(t)\le 2t(D_X(t)-d)`$ while $`I'(t)\ge2d`$. Letting $`t`$ decrease to zero forces $`d=0`$. The conserved angular momentum is also zero, by sampling times with small $`t\lVert X'\rVert^2`$ near zero. See [Endpoints](../ThreeBody/Endpoints.lean) and [Spin](../ThreeBody/Spin.lean).

Where the columns are independent there is consequently a symmetric matrix $`R`$ with $`X'=XR`$ and $`R'=-R^2-L_X`$. For any fixed vector $`q`$ and any time $`a`$, the derivative of

```math
(t-a)^2 q^\top R(t)q-(t-a)\lVert q\rVert^2
```

is $`-\lVert q-(t-a)Rq\rVert^2-(t-a)^2q^\top L_Xq`$. Moving $`a`$ to either endpoint of $`(0,T)`$ yields $`-\mathrm{Id}/(T-t)\le R\le\mathrm{Id}/t`$. The upper bound gives $`D_X(t)\le I(t)/t`$ and hence a finite virial limit at a continuous terminal position. This works even when two bodies collide there.

Now compare two motions $`X,Y`$ over the same time interval. Define

```math
G=4D_Y-3D_X-\mathop{\mathrm{tr}}\nolimits(R\,Y^\top Y).
```

The [derivative calculation](../ThreeBody/Comparison.lean) gives

```math
G'=\lVert Y'-YR\rVert^2+2V(Y)-3V(X)+\mathop{\mathrm{tr}}\nolimits(L_XY^\top Y).
```

The last three terms are a sum of $`c_i(b-a)^2(b+2a)/(ba^3)`$ where $`a=\lVert Xb_i\rVert`$ and $`b=\lVert Yb_i\rVert`$. Thus $`G`$ is nondecreasing. Its lower bound at the initial end is zero by the upper matrix bound and the chord estimate.

Suppose $`Y(T)=sX(T)`$ for $`s>0`$. The error $`E=Y-sX`$ satisfies $`\lVert E(t)\rVert^2/(T-t)\to0`$ by the terminal chord estimates. Expanding the quadratic term in $`G`$ about $`sX`$ leaves a term bounded below by $`-\lVert E\rVert^2/(T-t)`$ and a cross term $`2s\langle X',E\rangle`$. On each shrinking final interval one can sample a time with $`(T-t)\lVert X'\rVert^2`$ tending to zero, since the virial has a finite limit. Monotonicity now gives

```math
0\le G(t)\le4D_Y(T)-(3+s^2)D_X(T).
```

Swapping the roles of the curves gives the corresponding inequality with $`1/s`$. Together they force $`(s^2-1)^2\le0`$. At equality $`G`$ vanishes, so each of its derivative's nonnegative terms vanishes. In particular every pair length agrees. For different original clocks one first applies the Newtonian change of size and time. The result for original durations $`T,S`$ and original size ratio $`s`$ is $`S^2=s^3T^2`$.

At an interior meeting the velocity identities pass to the meeting time by continuity. [Ordinary differential equation uniqueness](../ThreeBody/Crossing.lean) then gives the same future as well. This continuation step is used only at a regular shape.

## Why alignment must occur

For equal masses set $`Z=2D_X-I\mathop{\mathrm{tr}}\nolimits R`$. Direct differentiation gives

```math
\begin{gathered}
\zeta'=-2\zeta Z/I,\\[5pt]
Z'= Z^2/I+ I\mathop{\mathrm{tr}}\nolimits L_X-2V +4(2V-D_X^2/I).
\end{gathered}
```

The final bracket is nonnegative by Cauchy–Schwarz. Two [elementary side-length estimates](../ThreeBody/EqualBounds.lean) give

```math
\begin{gathered}
I\mathop{\mathrm{tr}}\nolimits L_X-2V\ge(1-\zeta)V/5,\\[5pt]
I\mathop{\mathrm{tr}}\nolimits L_X-2V\ge5V/4\quad\text{when }\zeta\le1/20 .
\end{gathered}
```

In particular $`Z`$ increases weakly. The matrix bounds imply $`-2D_X\le Z\le D_X+I/(T-t)`$, so $`Z\ge0`$ and the latitude falls. If the limiting $`\zeta`$ at the initial collision were less than one, we would have $`Z\ge kD_X`$ for some constant $`k>0`$. Then $`(\log\zeta)'\le-k/t`$ by $`I\le2tD_X`$, which is inconsistent with $`\zeta\le1`$ near zero. [Pole](../ThreeBody/Pole.lean) checks this argument.

If an ejection stayed off the line forever, $`D_X`$ would become arbitrarily large since $`t\le8D_X(t)^3`$. Once $`\zeta(s)<1`$, the first estimate forces $`Z`$ to grow at least as a positive multiple of $`D_X`$ after a sufficiently long time. The logarithmic bound then forces $`\zeta\le1/20`$. The second estimate eventually forces $`Z>D_X`$ by a fixed fraction of $`D_X`$. This contradicts the upper matrix bound as $`T`$ increases. [Horizon](../ThreeBody/Horizon.lean) gives a finite version of this contradiction using just one observation at time $`s`$. Its bound is very conservative.

A finite supremum alone does not prove contact. The [construction](../ThreeBody/First.lean) joins compatible extensions. As $`t`$ approaches their supremum, $`D_X(t)\le tI(s)/s^2`$, so the chord estimate gives a limit for the positions. The limiting size is positive. If the limit had independent columns, the acceleration would be continuous there, the velocities would have limits, and a [local solution](../ThreeBody/Continuation.lean) could be joined across the endpoint with the same energy. That would contradict maximality. The limiting columns therefore lie on a line.

## How the paths fit together

If a traveler takes a fraction $`s`$ of the time from ejection to first alignment, where are they in the disk of shapes? The [disk homeomorphism theorem](../ThreeBody/DiskHomeo.lean) gives a single continuous answer for all endpoints. Its inverse is continuous too. If $`p`$ is the center, $`b`$ the chosen boundary point and $`f_b`$ the normalized history, the unique map $`\Phi`$ satisfies

```math
\Phi\big(p+s(b-p)\big)=f_b(s),\qquad 0\le s\le1 .
```

The center and every boundary point stay fixed. This is stronger than proving each arc continuous separately. Small changes in time and in the desired lineup can happen together, including at binary directions. The parameter $`s`$ measures elapsed time, so the map need not preserve distance from the center.

Here is the continuity argument. Represent a boundary point by $`(a^2,ab)`$ with $`a^2+b^2=1`$. The two choices of overall sign give the same shape. Take a sequence of such representatives and a sequence of time fractions, both convergent. [Compactness](Existence.md#2-keep-control-as-the-artificial-parameter-disappears) gives a subsequence of exact arcs converging to a candidate with the requested endpoint. The argument excluding a flat limit still applies. Uniqueness identifies its history. For a positive limiting time fraction, the common displacement bound gives convergence of the moving observation. At zero, first take a fixed short time when the limiting triangle is close to the pole. Monotonicity of $`\zeta`$ bounds every earlier observation, uniformly along the subsequence. This proves joint continuity by the subsequence criterion. See [MovingTime](../ThreeBody/MovingTime.lean) and [EndpointAngles](../ThreeBody/EndpointAngles.lean).

The [straight radii](../ThreeBody/PolarDisk.lean) give a continuous map from the compact cylinder of representatives and time fractions onto the closed disk. The gravitational histories give another. The two maps identify exactly the same pairs of inputs. All representatives agree at zero, and elsewhere the only ambiguity is the sign of the representative. Factoring one map through the other gives a continuous bijection of the compact disk to itself, hence a homeomorphism. The Lean statements `Shapes.planar_foliation` and `Shapes.spatial_foliation` also give uniqueness of this map.

This supplies a topological description in the equal-mass case of [Hsiang and Straume's Problem 7.8](https://arxiv.org/pdf/math-ph/0609076#page=57). It does not assert smooth dependence on the initial longitude, nor does it give the same conclusion for arbitrary mass ratios.

## Review boundary

The formal statements concern actual zero-energy motions with positive rank in the interior and continuous endpoint positions. A first contact at a binary means a limiting labeled configuration. There is no assumption that classical velocities exist at a binary and no choice of continuation through that collision. The source uses arc length on a sphere. The proof here uses labeled Gram coordinates on a single hemisphere and fractions of physical time. First contact and intersection depend only on the ordered shapes along each arc. The disk description identifies the two mirror copies unless one fixes a starting hemisphere. Checking this dictionary against the intended family in the paper is a particularly useful human review. The code does not derive the paper's initial-longitude parametrization or classify arbitrary starting data.
