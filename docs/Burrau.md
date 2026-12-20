# Permanent escape from Burrau’s triangle

[The theorem in the plane](../BurrauKernel.lean#L163) · [Kernel proof and reproduction](Kernel.md) · [Short calculation](../checks/burrau/README.md) · [Other approaches](#reproduce-the-calculation) · [The limiting periodic motion](Kepler.md) · [All 2,158 turns from time 72 to 1,000](../forecasts/Burrau.md)

Place three masses at the corners of a right triangle with sides 3, 4 and 5. Put mass 3 opposite side 3, mass 4 opposite side 4 and mass 5 opposite side 5. Let go of all three at once.

**The lightest body escapes forever. The two heavier bodies stay together. No two bodies ever collide.** Lean’s kernel checks the argument from the exact starting triangle, including every numerical step. [Rebuilding the large calculation](Kernel.md#reproduction) takes an extra command after the library build.

![The triangle at release, the paths through time 60 and the outgoing paths through time 72](data/burrau.svg)

The panels show [sampled positions](../checks/series/burrau_plot.py) at different scales. Two paths crossing on the page need not pass through that point at the same time. The proof checks the distances throughout each time interval, including between the plotted points.

## What was already known?

[Szebehely and Peters](https://doi.org/10.1086/110355) calculated this outcome in 1967. Several [earlier proof proposals](References.md#burraus-pythagorean-triangle) also address collision-free escape for the exact starting triangle. Here you can check in Lean how enclosures for a finite time lead to all three conclusions in [the question](https://lefttosolve.com/physics/p/pythagorean-three-body-problem-escape-proof). The [verification instructions](#reproduce-the-calculation) separate the proof from the numerical work.

## What the theorem says

Take Newton’s gravitational constant $`G=1`$, masses $`3,4,5`$ and zero initial velocities. The positions at time zero are

```math
\begin{gathered}
A=(1,3,0),\\[5pt]
B=(-2,-1,0),\\[5pt]
C=(1,-1,0).
\end{gathered}
```

Write $`r=|C-B|`$ for the distance within the pair and $`R=|A-(4B+5C)/9|`$ for the distance from the lightest body to the pair’s center of mass.

* Every pair stays at least $`1/2500`$ apart for **all real times**.
* The distance $`r`$ stays bounded for all time. Outside the central interval the bounds are explicit.

```math
\begin{gathered}
|t|\ge72\quad\Longrightarrow\quad
\frac{1}{648} < r(t)<2,\\[5pt]
R(t)\ge32+\frac32(|t|-72).
\end{gathered}
```

The lower bound on $`R`$ grows without limit. The two distances from the lightest body to each heavier body do too, since each is at least $`R-r`$. The inner pair can keep orbiting. Its separation need not approach a constant.

A [second argument](../BurrauTiming.lean#L16) improves the coefficient 3/2 in the display to **7/4** while keeping the same lower bound on the separation of the pair. This [test for arbitrary masses](Escape.md#a-second-test-with-no-parameters-to-choose) also applies to a [36–77–85 triangle](RightTriangle.md).

[`burrau_plane`](../BurrauKernel.lean#L163) states existence and uniqueness for the ordinary [Newton equations](../ThreeBody/SpacePlanarLaw.lean), starting from those exact positions and velocities. Uniqueness means agreement on any open interval containing time zero where another solution satisfies the same equations and initial data. No collision rule enters that statement. Starting at rest makes the motion symmetric under reversal of time.

### What Lean checks

| Part | Evidence |
|---|---|
| Why the bounds hold throughout every step | [Response to the gravitational force](../ThreeBody/SpaceNewtonRadixResponse.lean) and [propagation to the endpoint](../ThreeBody/SpaceNewtonRadixTravel.lean) |
| Why the terminal bounds hold at time 72 | [Joined step proofs](../BurrauKernel.lean#L97) and [the finite trajectory](../ThreeBody/SpaceNewtonRadixOrbit.lean) |
| Why those conditions control infinitely many future times | [Continuation](../ThreeBody/SpatialBurrauContinue.lean), [escape](../ThreeBody/SpatialBurrauForever.lean) and [time reversal](../ThreeBody/SpatialBurrauRest.lean), proved in Lean |
| Why the proof covers the exact starting triangle | [The all-time motion](../BurrauKernel.lean#L143) and [the planar result](../BurrauKernel.lean#L163) |
| How the numerical inequalities were checked | [Kernel reduction](Kernel.md) of 3,896 steps in 82 blocks, followed by proof replay |

The [closed proof](Kernel.md) has no hypothesis about a program’s output. There is also a [conditional theorem](../ThreeBody/SpatialBurrauClassical.lean) that uses `Newton.Burrau.test gs = true`. For that route the compiled and interpreted [Lean reader](../RunBurrau.lean) both accepted all 3,896 proposed steps and printed identical results. You can compare the two verification methods below.

With the total mass and gravity known, [the size record identifies the masses](Weigh.md). The [proof for the exact release](../Readings.lean#L48) and [the proof for the surrounding box](../Readings.lean#L41) each use the completed calculation. A finite list of exact derivatives also suffices, though its shortest length is unknown.

A separate [six-reading calculation](SixReadings.md#what-the-six-readings-mean) uses the distances and their accelerations at release. [These values](../ThreeBody/SpatialWeighRelease.lean#L46) identify 3, 4 and 5 at their respective corners with gravity set to one, even without the total mass.

## Why time 72 is enough

At that time the lightest body is already far away. Even if the pair keeps pulling it back forever, the total pull left is too small to reverse its motion. There is a second danger. A bound pair can still hit head-on. We bound how much the escaping body can change the pair’s angular momentum, which measures its sideways motion.

Write $`x=C-B`$, $`y=A-(4B+5C)/9`$, $`u=\dot x`$, $`v=\dot y`$, and $`J=x_0u_1-x_1u_0`$. The four exit tests and rounded values from the separate interval calculation are

| Quantity at time 72 | Sufficient condition | Approximate value |
|---|---|---:|
| Distance within the pair | $`0<r<2`$ | 0.86886 |
| Distance to the pair | $`R\ge32`$ | 33.23303 |
| Speed away from the pair | $`y\cdot v/R\ge2`$ | 2.32767 |
| Magnitude of the pair’s angular momentum per unit reduced mass | $`\lvert J\rvert\ge1/4`$ | 0.33425 |

Here is the [argument in Lean](../ThreeBody/SpatialBurrauProgress.lean). At elapsed time $`s=t-72\ge0`$, suppose for the moment that $`1/648\le r\le2`$ and $`R\ge30+s`$ have held so far. Both outer distances are at least $`28+s`$. We show that the motion stays **strictly inside** these bounds.

1. **The light body keeps moving away.** The [relative acceleration](../ThreeBody/SpatialBurrauForce.lean) has magnitude at most $`12/(28+s)^2`$. Its integral over the whole future is at most $`12/28`$. The velocity component in the direction of $`y(72)`$ started at 2 or more. It stays above $`3/2`$. Hence $`R\ge32+(3/2)s`$.
2. **The pair cannot lose all its sideways motion.** The internal pull is along $`x`$ and contributes no torque. Only the difference between the light body’s pulls on the two heavier bodies can change $`J`$. This gives $`|\dot J|\le 2/(28+s)^2`$. Its total effect is at most $`2/28`$. Thus $`|J|\ge1/4-2/28>1/6`$.
3. **Energy keeps the pair together.** The total energy in the center-of-mass frame is $`-769/60<-12`$. The two outer potential terms sum in magnitude to at most $`27/28<1`$. The energy identity gives $`(10/9)|u|^2+11\le20/r`$. Hence $`r<2`$. Since $`J^2\le r^2 |u|^2<18r`$, the previous step gives $`r>1/648`$.

The strict bounds rule out a first failure of the assumptions. They also prevent any finite end of the motion. On each finite time interval the positive distance bounds keep the forces bounded. Before time 72 the step checks supply the needed positive bounds. The [time reversal argument](../ThreeBody/SpatialBurrauPythagorean.lean) extends them to negative times.

## What changes if the launch is imperfect?

The [kernel proof](../BurrauKernel.lean#L124) covers a small **three-dimensional neighborhood**. Keep the masses and gravity fixed. Each of the nine position coordinates and nine velocity components can change independently by up to $`2^{-1200}`$ in the units used here. The position and velocity of the center of mass can change. The triangle can leave its original plane.

That tolerance is about $`5.81\times10^{-362}`$. This establishes persistence for some changes of the initial conditions. Its size leaves little room for practical measurement errors.

The [kernel proof’s starting box](../ThreeBody/SpaceNewtonRadixLedger.lean#L30) uses twice the coordinate radius as a vector bound, enough for three independent coordinate errors. Lean checks the [initial energy bound](../ThreeBody/SpatialBurrauBinding.lean). For motion into the past, reversing all the starting velocities gives another point of the same box. [Uniqueness under time reversal](../ThreeBody/SpatialBurrauBoth.lean) then controls both directions, even when the individual trajectory loses its time symmetry.

A [separate calculation through about time 60.59](Early.md) allows much larger changes, up to $`2^{-55}`$ in each position and velocity component. The [wider result](../ThreeBody/SpatialBurrauEarlyFamily.lean) has a different assumption. The numerical work that encloses the trajectories up to that time runs outside Lean.

### How fast does mass 3 leave?

For every such launch there is a fixed vector $`U`$ toward which the velocity of mass 3 relative to the pair converges. Its length is at least $`11/7`$. For $`s=t-72\ge0`$, [the limiting velocity](../ThreeBody/SpatialBurrauVelocity.lean) and the [position estimate](../ThreeBody/SpatialBurrauTrack.lean) satisfy

```math
\begin{aligned}
|U-v(t)|&\le \frac{12}{28+s},\\[3pt]
|y(t)-y(72)-sU|&\le 12\log(1+s/28).
\end{aligned}
```

The second bound gives a simple way to visualize the long-term motion. A straight line drawn at the limiting velocity travels a distance proportional to time. The possible error in using it to predict the position grows at most as the logarithm of time.

The [pair’s angular momentum component](../ThreeBody/SpatialBurrauTurnLimit.lean) has a nonzero limit $`J_\infty`$. Its energy in its own center-of-mass frame approaches a [strictly negative value](../ThreeBody/SpatialBurrauEnergyLimit.lean). With $`E`$ the total energy in the three-body center-of-mass frame,

```math
\begin{gathered}
|J_\infty|\ge1/5,\qquad |J(t)-J_\infty|\le\frac{24}{(28+s)^2},\\[5pt]
\frac{10}{9}|u(t)|^2-\frac{20}{r(t)}
\longrightarrow E-\frac98|U|^2<-14.
\end{gathered}
```

[The full statement](../ThreeBody/SpatialBurrauPermanent.lean) and [proof index](AuditRobustEscape.md) use the same finite check as the exact release. The shorter Python check concerns the single launch from rest.

### What happens to the pair?

From mass 4, the path of mass 5 [approaches a fixed ellipse](Ellipse.md). Starting at any time after 72, a two-unit interval suffices for the pair to come close to every point of the ellipse, with an explicit error that tends to zero. [The additional verification](Kernel.md#the-escape-speed-and-two-unit-windows) covers the exact release and nearby starts that tilt the orbital plane.

The relative speed of each pair [takes every value from 4 to 19](Speeds.md#two-checked-examples) in every sufficiently late interval of one limiting period. This includes the speed of mass 3 relative to mass 4, and separately its speed relative to mass 5. The escape speed above uses their center of mass.

Even the distance to one fixed companion [repeatedly decreases](Reversals.md) at more than eight units per unit time while the other distance increases. The [exact result](../Orbits.lean#L73) and [spatial family](../Orbits.lean#L68) cover arbitrarily late intervals.

## Reproduce the calculation

### Full kernel check

Use the [separate build and replay commands](Kernel.md#reproduction) to verify the [planar theorem](../BurrauKernel.lean#L163) and the [spatial neighborhood](../BurrauKernel.lean#L124). For the faster checks below, the computation through time 72 happens outside the kernel.

### Short independent route

From the repository root run

```sh
python3.12 -I -S -B -O checks/burrau/run.py
```

This takes about 40 seconds on one test machine. It uses only standard-library integer arithmetic. Expect 3,895 steps and a final line `{"interval": ["1", "1"]}` meaning all three conclusions hold. The [short proof](../checks/burrau/README.md) explains the rounding, the exact time check and the error bounds. Its [optional diagnostics](../checks/burrau/README.md#additional-checks) include a 4,500-step rerun at higher precision.

The short route generates its own trajectory in relative coordinates. It uses no file from the large calculation. The [alternative Lean theorem](../ThreeBody/SpatialBurrauRectangles.lean) takes the continuous distance bound and eight final coordinate intervals from that argument. The Python arithmetic and its error analysis up to time 72 still require separate review.

### Lean route

Use the [pinned Lean build](Verification.md), Python 3.12, a C++17 compiler, GMP including the C++ headers and `pkg-config`. The generator and separate interval check also need `python-flint==0.9.0`. Allow at least 1.5 GB for the generated list, in addition to the Lean build. From the repository root, use a fresh output name for the list.

```sh
lake build ThreeBody.SpatialBurrauClassical
mkdir -p .local
c++ -std=c++17 -O3 -Wall -Wextra -Werror -isystem "$(pkg-config --variable=includedir gmpxx)" checks/series/newton_jets.cpp -o .local/newton_jets $(pkg-config --libs gmpxx)
python3.12 checks/series/burrau.py .local/burrau72.wtn
lake env lean --run RunBurrau.lean .local/burrau72.wtn > burrau.out
head -n 1 burrau.out
python3.12 checks/series/burrau_fault.py .local/burrau72.wtn
python3.12 checks/series/burrau_check.py .local/burrau72.wtn
```

The [generator](../checks/series/burrau.py) proposes the list. A proposal has no authority to certify itself. The reader starts with the prescribed triangle, checks each step, passes its enclosure to the next step and tests the final time and box. Expect `accepted 3896 steps to 72, 1145069 rows`. The row count is the sum of stored lengths for the first position component. The generator counts Taylor coefficients before trimming and reports 1,167,091 rows instead.

| File on the reference run | SHA-256 |
|---|---|
| `.local/burrau72.wtn`, 1,464,614,173 bytes | `d5a1cdcbaba425f743f6b9e3b941541a6f15c6ed4ac42d2dcb90f86e20b74b2e` |
| `burrau.out`, standard output only | `19f6cbf3a39b102e041597e2045a9a25d311112fd0290026750c74ddf8a74b9a` |

The reference generator took about eight minutes. Lean took about 32 minutes in the interpreter and 23 minutes compiled. Progress and timing go to standard error. The hash identifies a particular successful run. Every new list must pass the reader, even if it has the same number of steps.

* The [fault tests](../checks/series/burrau_fault.py) require rejection of 13 damaged or incomplete files, including a changed velocity, a repeated step and an inflated distance bound.
* The [interval check](../checks/series/burrau_check.py) reuses the times and position polynomials. It ignores the claimed distance bounds, force polynomials, error budgets and Lean result. It estimates the force residual on complex disks and propagates a new error bound. It checked 77,920 conservation constraints and all four exit conditions.
* To regenerate the diagram, run `python3.12 checks/series/burrau_plot.py .local/burrau72.wtn .local/burrau.svg`. Its lines join the starting points of the steps. Only the proof controls the entire path.

## Questions for independent review

1. Do the masses, signs, units, [starting positions](../ThreeBody/SpacePlanarFrame.lean#L83) and [zero velocities](../ThreeBody/SpacePlanarLaw.lean#L33) match the physical question? Are all three conclusions present in [the final theorem](../BurrauKernel.lean#L163)?
2. Can another implementation [regenerate the proof blocks](Kernel.md#reproduction) and recover the same all-time theorem? Do the steps cover every intervening time through the closest passes?
3. In the [short method](../checks/burrau/README.md), do the residuals and changes of coordinates preserve outward bounds through the closest passes? Can a different validated solver reach the same exit region?
4. Does the [torque estimate](../ThreeBody/SpatialBurrauSpin.lean) exclude binary collision throughout the infinite future? How do the assumptions and bounds compare with the [other proposed proofs](References.md#burraus-pythagorean-triangle)?
