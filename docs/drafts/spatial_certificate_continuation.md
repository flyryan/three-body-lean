# Enclosing positions in three dimensions

[Subject index](README.md#background-for-the-size-calculations) · [Reader’s guide](../SizeRecords.md) · [Lean coverage](../ProofIndex.md)

**Research draft.** The full argument has not been verified in Lean.

Consider the Newtonian three-body problem in three dimensions, with positive
computable masses and gravitational constant, and computable initial
positions and velocities with strictly positive pair distances. Work in the
center of mass frame. Continue isolated binaries by the analytic
Kustaanheimo–Stiefel (KS) rule. This choice of continuation agrees with the
analytic Levi-Civita passage for planar motion.

**Theorem.** One algorithm takes these initial data, a rational physical
time $`T`$, and a positive rational error tolerance. It returns a finite
chain of rigorous trajectory enclosures and an enclosure of all positions
at $`T`$ of the requested accuracy whenever the binary-regularized orbit
exists on an open physical-time interval containing the segment from zero
to $`T`$. In particular, if the initial total angular momentum is nonzero,
the algorithm terminates for every finite rational $`T`$. A separate
velocity refinement terminates at targets where all three distances are
strictly positive. The position algorithm works at an exact binary
collision and needs no classification of its target as an ordinary state
or a collision.

The analytic continuation and the exclusion of triple collapse at nonzero
angular momentum are classical results of Sundman theory. The construction
here uses computable initial data and specifies what finite interval
certificates can be required to output. See
[Sundman](https://doi.org/10.1007/BF02422379) and
[Zhao, §3](https://arxiv.org/abs/1308.2484).

## Computable spatial chart maps

Use the Jacobi coordinates and the KS Hamiltonian of the collision-trace
section. In particular $`x=Q(u)`$, $`\rho=|u|^2=|x|`$, and the
gauge constraint is $`w\cdot iu=0`$. At an ordinary point
$`x=(X,Y,Z)`$ with $`r=|x|>0`$, either $`r+Z>0`$ or $`r-Z>0`$. In
those open sets, respectively, choose the following circle representatives:

```math
 \begin{array}{ll}
 u_1=\sqrt{(r+Z)/2},&u_2=(X-iY)/(2u_1),\\ u_2=\sqrt{(r-Z)/2},&u_1=(X+iY)/(2u_2).
 \end{array}
```

For physical pair momentum $`p=\mu\dot x`$, set $`w=DQ(u)^Tp`$;
in the other direction set $`p=DQ(u)w/(4\rho)`$. These are inverse
on the constrained cotangent variables up to the circle action, since
$`DQ(u)DQ(u)^T=4\rho\mathop{\mathrm{Id}}\nolimits`$ and
$`\ker DQ(u)=\mathbb R\,iu`$. The two representatives on an overlap
may differ by a phase at the switching point. Keep that phase fixed when
comparing the two lifted solution arcs. At each transition, initialization from the
physical state establishes the exact circle momentum and energy
constraints. Gauge choices have the same ensuing physical solution by
symmetry and uniqueness. Changing the selected pair means projecting
to Cartesian variables on a noncollision overlap and forming the next
Jacobi coordinates. This projection and the radicand tests are analytic
on their stated open domains.

Continuously retaining the same KS chart through a binary is essential.
At $`u=0`$ the Hamiltonian gives $`|w|^2=8\mu\kappa`$, and then
$`du/d\tau=w/(4\mu)\ne0`$, so this chart gives a unique physical
continuation. The initial lift of an incoming arc exists up to the binary
and has a finite limit in this chart, as shown in the collision-trace
section. To use interval Taylor steps, append the two reciprocal exterior
distances. If an exterior vector is $`D_a`$ with reciprocal $`s_a`$,
differentiate by $`s_a'=-s_a^3 D_a\cdot D_a'`$ in fictitious time.
The Hamiltonian vector field and these equations then have polynomial
right-hand sides in the lifted variables. Exact initialization on the
positive reciprocal graph makes the lifted motion coincide with the
analytic KS motion as long as exterior distances stay positive. Interval
coefficients for computable input parameters are refined along with the
initial-state enclosures, or the parameters may be appended with zero
derivative.

## Finite maximal endpoints

In a selected-pair KS chart the inertia and its physical first derivative
extend continuously at a binary. In fact

```math
 I=\mu\rho^2+\nu|y|^2,\qquad I'=u\cdot w+2y\cdot P.
```

For the first term, $`d\rho/d\tau=(u\cdot w)/(2\mu)`$, while
$`dt/d\tau=\rho`$. The displayed formula holds off the binary and gives
the derivative there by continuous extension and the mean value theorem.
An ordinary or binary chart has a uniform existence time on a sufficiently
small neighborhood in its own clock, with a strictly increasing physical
clock. In particular there are finitely many binary events on a compact
prefix of an existing orbit. Otherwise their accumulation point would
contradict the isolated zero property in its chart.

Suppose a maximal regularized orbit has a finite terminal physical time.
Its smallest pair separation must tend to zero. Otherwise a sequence
approaching the endpoint has all pair distances bounded below, the energy
then bounds all speeds, and elementary local existence with uniform force
and force-derivative bounds provides a common positive continuation time
from that sequence. On collision-free portions
$`I''=4E+2U`$. Continuity of $`I'`$ through the isolated binaries therefore
makes $`I-2Et^2`$ convex, so that $`I`$ has a limit in $`[0,\infty]`$
at the terminal time.

If this limit is positive, the diameter is eventually bounded below by
some positive $`d`$. As the smallest separation tends to zero, there is
eventually exactly one pair with separation less than $`d/3`$. By
continuity its label is constant. The two other separations stay bounded
below. The outer acceleration is uniformly bounded, giving finite limits
for $`y,P`$, with $`y\ne0`$. This reasoning applies across all events on
each compact prefix, since $`y,P`$ extend continuously in the terminal
pair's chart. Use that chart for the whole terminal interval, carrying a
continuous choice of phase through any earlier binary. Its lifted
variables satisfy $`u\to0`$, $`|w|^2\to 8\mu\kappa`$, and $`w'\to0`$
in the fictitious clock. These limits follow from the energy shell and
bounded exterior forces. In particular

```math
 \frac{d^2\rho}{d\tau^2}
 = \frac{|w|^2}{8\mu^2}+\frac{u\cdot w'}{2\mu}
 \longrightarrow \frac{\kappa}{\mu}>0.
```

Thus the terminal fictitious time is finite, because a function with a
positive lower bound on its second derivative on an infinite tail cannot
tend to zero there. The bounded analytic field then gives a limiting
state with positive exterior separations and nonzero $`w`$. Its KS
continuation extends beyond the terminal physical time, a contradiction.

The remaining finite endpoint has $`I\to0`$. The total angular momentum
$`J=x\times p+y\times P`$ is unchanged at an isolated binary because
$`|x\times p|=O(\sqrt{\rho})`$ and $`y,P`$ have common limits there.
At ordinary times the kinetic energy $`K_{\rm kin}`$
satisfies $`|J|^2\le 2I K_{\rm kin}`$ and
$`I''=2K_{\rm kin}+2E`$. If $`J\ne0`$, sufficiently close to a
putative collapse one has $`I''\ge |J|^2/(2I)`$. Convexity there and the
positive function's terminal limit zero give $`I'<0`$. Multiplying the
inequality by $`I'`$, and integrating across finitely many binaries on a
compact prefix using continuity of $`I'`$, gives

```math
 \frac{I'(t)^2-I'(t_0)^2}{2}
 \le \frac{|J|^2}{2}\log\!\frac{I(t)}{I(t_0)}.
```

The right side tends to minus infinity, which contradicts the lower bound
on the left side. Time reversal gives the same statement for the other
time direction.

## Finding a finite certificate without deciding collision

Take $`T>0`$. For negative $`T`$ reverse time and negate any recovered
velocities to report them in the original time direction. At zero return
the initialized positions. A regularized orbit extending beyond $`T`$ has a
finite ordered cover by the collision-free physical chart and binary KS
charts with separated exterior bodies. Near each binary use the chart of
its own pair. Place transitions at ordinary points, so all chart changes
satisfy strict separation and positive radicand inequalities. Those
inequalities, and the final endpoint condition $`t_{\rm end}>T`$,
persist under small endpoint changes. The chart lengths may therefore be
chosen rational in the clock of each chart, measured from the exact
incoming point. The final clock of one chart, a computable real carried
as an interval, becomes the initial clock of the next.

Enumerate finite candidate chains of chart choices, positive rational
durations, Taylor step meshes and precision refinements. Test the
transition domains, strict endpoint clock inequality, and interval
existence and remainder checks throughout all step tubes. Assign finite
trial budgets and revisit each candidate with increasing budgets.
On each actual compact segment, finite interval Taylor certificates at
arbitrary accuracy exist by the forward enclosure theorem, applied to
the corresponding polynomial lift. The transition maps are analytic on
the compact noncollision overlaps used in a successful chain. The
certificate tests for a sufficiently fine chain therefore terminate
successfully. This proves completeness of the search for the stated
domain. No positivity requirement is placed on the separation of the
pair being regularized.

For a position enclosure, evaluate two chart times with certified
physical clocks on opposite sides of $`T`$, and enclose the position over
their bracket. If necessary split the bracket at a chart overlap. Such
strict clock brackets exist even at a binary, since the clock is
strictly increasing through an isolated zero of $`u`$. At a binary the
inverse clock can be conditioned without testing $`u=0`$. If a unit
direction $`e`$ has $`e\cdot u'\ge m>0`$ on the bracket, then

```math
 t(\tau_2)-t(\tau_1)
 \ge \int_{\tau_1}^{\tau_2} (e\cdot u)^2\,d\tau
 \ge \frac{m^2}{12}(\tau_2-\tau_1)^3 .
```

For the last bound subtract the mean of $`e\cdot u`$, express its
variance as a double integral of squared pairwise differences divided
by twice the interval length, and use monotonicity and the derivative
bound. The variance lower bound holds for near misses as well. In an
ordinary chart one instead uses a positive lower clock rate. A search
for finer brackets and more accurate tube enclosures eventually gives
the requested position accuracy by continuity. At an ordinary target
the same argument applies to velocity using strict separation and the
momentum projection. At a binary the regularized chart state and
positions are finite, while the physical pair velocities diverge.
