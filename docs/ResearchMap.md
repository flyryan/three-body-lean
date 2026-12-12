# How close are we to a general solution?

[Project](../README.md) · [Timeline](Timeline.md) · [Formal checks](Verification.md) · [Literature](References.md)

Put three stars in a computer. Specify their masses, starting positions and velocities. Where are they twelve years later? Will two collide? Will all three eventually fall into one point? Could you work backward from a measurement of the size of the system to find out how it started?

Those questions have different answers. **For prediction over a specified finite time, there is a working method on difficult examples and a proposed general construction up to total collision. For deciding the entire future from arbitrary input, large gaps remain.** There's no defensible percentage that combines these two kinds of progress.

The mathematical model treats each body as a point and uses Newtonian gravity. Real stars have size and internal structure. The model contains no prescription for a merger, an explosion or the dissipation of energy when all three coincide.

## What already existed

Away from collisions, Newton's differential equations determine a unique local motion. A collision of just two bodies can be handled by a change of coordinates and a different clock. In 1912, [Karl Sundman](https://projecteuclid.org/journals/acta-mathematica/volume-36/issue-none/M%C3%A9moire-sur-le-probl%C3%A8me-des-trois-corps/10.1007/BF02422379.pdf) gave a convergent series solution for the case of nonzero total angular momentum. That condition rules out total collapse. [Moeckel and Montgomery](https://arxiv.org/abs/1202.0972) explain how to treat all three binary collision singularities in the plane. [Majorant series for the N-body problem](https://arxiv.org/abs/2103.12839) discusses explicit convergence bounds and time changes.

These results leave plenty to do. A convergent series can take an impractical number of terms. An accurate simulation can miss an event between two samples. Predicting positions before a collision is a different task from deciding whether the collision will occur.

## What to trust here

**Lean** means the linked statement has been checked against its definitions. **Written argument** means the project has a proposed derivation for mathematical review. **Computation** means an example has a numerical or exact-arithmetic check in the research materials. Some questions have more than one kind of evidence. Only the linked Lean declarations carry a formal guarantee here. The early experimental software and full working papers are outside this proof library.

## 1. Which paths are forced by an endpoint?

**Lean.** In the action problem, a fast path pays a high kinetic cost. A path that brings bodies close pays a high potential cost. To compare two paths, add these costs over the trip. For certain straight-line expansions out of collision the lowest possible cost is attained on the line. With equal outer masses the dividing value is a middle mass of $55/4$ times either one. The [Euler proof](Euler.md) handles arbitrary positive masses, includes equality, and allows the competitors to move in space and vary their travel time. The threshold itself has a [published precedent](References.md).

**Lean.** Start with equal masses and zero energy at triple collision. Follow a triangle that changes shape. It must reach a first alignment. [Every possible lineup is reached](Existence.md), even when two bodies coincide at contact. Each fixes the earlier shape history. In fact every intermediate shape other than the equilateral starting shape determines both a unique history and a unique time fraction. The [first-alignment proof](FirstAlignment.md) explains what is fixed and which symmetries are ignored. A [continuous, reversible map of the disk](FirstAlignment.md#how-the-paths-fit-together) describes how the entire family changes if we move the target lineup.

**Written arguments.** Several related questions use the same idea of comparing paths via the squared side lengths. The drafts study the best path between two triangles of prescribed size and shape, the [distinct question of dropping a triangle from rest](References.md#a-distinct-initial-condition), and what changes when the masses differ. One prediction is especially testable. On one side of the mass threshold an entire interval of first alignments may become inaccessible. The equal-mass proof alone does not establish this extension.

## 2. Can we work backward from triple collapse?

A **direct collapse** starts from a specified genuine triangle and reaches total collision without lining up on the way. The triangle may first grow, turn around and then shrink. A binary collision necessarily counts as an alignment.

**Written argument.** With the masses and center-of-mass motion fixed, the proposed direct-collapse theorem gives a unique velocity for a prescribed positive remaining time. The draft also gives uniqueness at prescribed nonnegative energy or prescribed nonnegative inward rate of change of half the squared size. These are alternative inputs. The proof compares two proposed paths globally. The full result includes existence, which is a separate obligation from proving that two candidates must agree.

**Computation.** The distinction matters at negative energy. In an example with masses 17, 26 and 41, place the bodies at $(0,0)$, $(1,0)$ and $(3/5,7/10)$. At centered energy $-35/8$ the project found two launches that lead to triple collision. One shrinks immediately and arrives around $1.106$. The other expands first and arrives around $6.152$. Other velocities can lead to permanent escape. These observations are specific to the prescribed input and the velocity certificates in the working materials.

**Written arguments for review.** Once earlier alignments and binary encounters are allowed, the direct-collapse uniqueness question changes. The project studies the count of possible launches, including a proposed finite count at zero energy, families of nearly flat triangles with many launches, and bounds on how many alignments can occur before the final approach. It also studies which zero-spin motions avoid future alignment and how to prescribe the velocities of escaping bodies at infinity.

## 3. Can we predict through a collision?

**Computation.** In the spatial example two bodies meet at exactly $t=1/4096$. A separate construction supplies the exact collision time as a check. The solver starts with ordinary incoming data. It gives intervals enclosing the positions before the collision, at the collision and on the outgoing branch selected by binary regularization. An ordinary velocity for the colliding pair at the instant of contact is not part of that claim.

**Written argument and computation.** A newer construction uses one polynomial system for all three possible pairs and a clock that slows physical time near a collision. It is intended to represent the orbit up to its first triple collapse, even with zero angular momentum. The duration in the new variable can be infinite while only finite time passes on the physical clock. To turn that representation into a useful prediction we need to bound how much transformed time and how much precision a particular request requires. A proof for the transformed equations alone cannot answer that.

**Computation.** For two equal-mass collapse tests the solver enclosed the exact answers $1/3$ and $\pi/4$. The second run had a promised upper time. Tests with a changing unequal-mass triangle use separate series calculations to check the remaining time. Passing through an isolated two-body event and choosing what happens after three bodies coincide are physically distinct questions.

## 4. What happens after repeated close encounters?

**Computation.** Consider the following spatial input with $G=1$.

| Body | Mass | Position | Velocity |
| --- | ---: | --- | --- |
| A | 3 | $(1,3,0)$ | $(10^{-6},0,10^{-3})$ |
| B | 4 | $(-2,-1,0)$ | $(-7.5\times10^{-7},0,-2\times10^{-3})$ |
| C | 5 | $(1,-1,0)$ | $(0,0,10^{-3})$ |

Find every local minimum of a pair's separation at or below $0.6$ between times 0 and 12. Two recorded interval runs, using different step sizes and polynomial degrees, give these seven events. The values below are rounded for reading.

| Time | Pair | Closest separation |
| ---: | :---: | ---: |
| 1.879348 | B–C | 0.009705 |
| 3.024215 | A–C | 0.571449 |
| 3.800511 | B–C | 0.061151 |
| 6.897699 | A–C | 0.103244 |
| 8.759772 | B–C | 0.008528 |
| 9.962827 | A–C | 0.461677 |
| 11.611852 | B–C | 0.165602 |

A small error in the first pass can affect which side of another body the next pass takes. An enclosure is useful only if it contains the true path throughout. The two recorded simultaneous-regularization runs used 72 and 144 steps, respectively, at different orders and precisions. The earlier switched-coordinate solver took 1,422 steps out of a proposed allocation of 2,048. The cost of a step is different for each method.

**The gap.** In these tests, the proof that the chosen budget suffices uses the computed trajectory. Predicting the required work cheaply in advance from the starting numbers alone is a stronger question. Separate initial-data estimates cover a short prefix and provide much more conservative longer-horizon bounds. Counting all minima also requires excluding unobserved events between the reported ones.

## 5. How much can one measurement reveal?

**Written arguments and exact arithmetic.** The scalar observable is the moment of inertia about the center of mass, a mass-weighted measure of the system's spread. Its rate of change tells us whether the triangle is getting larger or smaller. Higher derivatives can carry information about shape and velocity.

The July calculation tested whether a short list of derivatives serves as a system of local coordinates when certain conserved quantities are fixed. Exact nonzero determinants certify rank at example points. In those regular cases the inverse-function argument distinguishes sufficiently nearby states once the relevant symmetries are removed. The early spatial test used derivatives through order six, and the planar one through order four.

Further work examined unknown masses, ambiguous symmetric configurations, sensitivity to noisy observations, and reconstruction when a generic binary collision is visible in the exact record. Recovering a state locally, identifying a state globally and predicting from that state are three separate problems. The figure-eight simulation at the start of the experiment tested numerical accuracy on a [known orbit](https://arxiv.org/abs/math/0011268).

## 6. Which questions might require more information?

**Written arguments for review.** If input is a program that will give you as many digits as you request, an exact yes-or-no decision may be harder than computing an approximation. Imagine checking whether a number is exactly zero. Every finite string of zeros you see could be followed by a nonzero digit. To turn this observation into a theorem about gravity one must construct actual initial conditions whose outcomes encode that distinction.

One recent draft considers returning the whole path, setting its centered positions to zero after the end of the physical solution. This is a way to put paths of different lengths on a common time axis. The zeros encode a stop signal and have no predictive meaning after collapse. Another proposed output is the accumulated squared size of the system. The draft asks whether requesting this one number can require the same information as requesting the entire history.

The project studies three separate requests. Does a collapse ever occur? Does it occur before a deadline? Can positions be computed at a requested time that might equal the final instant? The latest drafts propose different computational limits for those requests, especially at negative energy. Their lower-bound arguments need specialist scrutiny. Claims about an unlimited stream of input digits do not by themselves establish an impossibility for a finite list of exact rational inputs.

## What would count as a general solution here?

1. **Specify the input and the promise.** An exact formula, a sequence of increasingly precise approximations and a measured interval carry different information. A request for time strictly before collapse has a different guarantee from one that may land exactly at collapse.
2. **Predict with verified error bounds.** Connect the regularized equations to Newton's equations through every isolated binary collision, verify the clock inversion and bound the cost in the physical units the caller uses.
3. **Recognize the final approach.** Cover arbitrary mass ratios, zero angular momentum, negative-energy returns and histories that have already passed through alignments. State precisely where only an unresolved outcome can be justified.
4. **Separate physical continuation from prediction.** If a question asks what emerges after total collapse, specify an additional physical law. A numerical rule for joining two solutions would be a modeling choice.

The most useful review now would connect the formal statements to the intended mechanics and test the remaining written claims against the literature. A single missing hypothesis can change the scope of a result.
