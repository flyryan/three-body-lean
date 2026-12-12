# Three bodies under gravity

[Research map](docs/ResearchMap.md) · [Euler proof](docs/Euler.md) · [First alignment](docs/FirstAlignment.md) · [Direct collapse](docs/DirectCollapse.md) · [Timeline](docs/Timeline.md) · [Verify in Lean](docs/Verification.md) · [Literature](docs/References.md)

Given the masses, positions and velocities of three bodies, how accurately can we predict what gravity will do to them? This project includes computer-checked proofs about how they move apart after a collision and calculations that follow them through close encounters.

## How close are we to a general solution?

**There’s no general test here that tells us whether three bodies will ever collide at one point.** We can prove what happens for certain kinds of motion and make accurate predictions over a fixed time in difficult examples.

Imagine checking the bodies’ positions once a second. Two could come close and separate again between checks. A simulation faces the same problem.

In [one test](docs/ResearchMap.md#4-what-happens-after-repeated-close-encounters), the solver took 72 steps and checked the motion between them. It found seven close passes. A second run took 144 steps and found the same seven. A separate calculation gives formulas for the times and distances when we multiply all three starting velocities by the same factor from −2 to 2.

Now change just one body’s velocity. **Before running the simulation, can we tell how many steps will guarantee we catch every close pass?** We don’t yet have a practical way to answer that for arbitrary starting conditions.

The [research map](docs/ResearchMap.md) explains [Sundman’s 1912 solution](docs/ResearchMap.md#what-already-existed) and why predicting motion after total collision requires an extra physical assumption. Where a result below says **Lean**, you can [run a proof checker](docs/Verification.md) to verify the mathematics against the stated assumptions.

| Question | Evidence in this repository |
| --- | --- |
| When does a straight expansion minimize action? | [Lean proof and short argument](docs/Euler.md) |
| Can every first lineup be reached, and does it determine the whole earlier shape history? | [Lean proof for zero-energy ejections](docs/FirstAlignment.md) |
| Which starting velocities lead to total collapse? | [Lean proof of a unique launch for each collapse time](docs/DirectCollapse.md) |
| Can we predict through a two-body collision or many close encounters? | [Method and computational results](docs/ResearchMap.md#3-can-we-predict-through-a-collision) |
| Can measurements of overall size reveal the original triangle and velocities? | [Local recovery and its limits](docs/ResearchMap.md#5-how-much-can-one-measurement-reveal) |
| When is exact knowledge of the starting numbers necessary? | [Questions about decidability](docs/ResearchMap.md#6-which-questions-might-require-more-information) |

## When does the straight path win?

Imagine three bodies moving apart from a common point. They stay on a line, and the ratio of the two gaps stays the same. Mathematicians call this an *Euler homothetic ejection*.

Freeze the scene. Could the bodies have reached those same positions along a path that bends away from the line and has lower *action*? Action is a way to score a path. Moving faster adds to the score. So does spending time very close together. Here, competing paths can also take different amounts of time.

**If the outer bodies have equal mass, the dividing line is 13.75 times the mass of either one.** When the middle body is that heavy or heavier, the straight path has the lowest possible action. Below that mass, a bent path can do better even in the same travel time.

[Earlier work](docs/References.md#the-earlier-threshold-in-the-isosceles-problem) found the same number for a symmetric case. [The Lean proof](docs/Euler.md) allows paths that break the symmetry and gives a test for unequal masses at any nonnegative energy.

## What happens when the triangle changes shape?

Start three equal masses at a common point and let them fly apart with zero total energy. They form a triangle that changes shape. Will they eventually line up? Could two different histories reach the same first lineup?

**They will line up. Each possible first lineup determines exactly one earlier sequence of shapes.** This includes lineups in which two bodies meet. Here we keep track of which body is which and choose one orientation of the triangle. Its overall size, position and rotation don’t count as changes of shape.

Picture a map of all possible triangle shapes. An equilateral triangle sits at the center of a disk. The lineups sit on the rim. The [whole-disk proof](docs/FirstAlignment.md#how-the-paths-fit-together) shows how to bend the straight paths from the center to the rim into the paths gravity follows. The paths never cross away from the center. Knowing one intermediate shape tells you which lineup comes next and what fraction of the journey has passed.

This is the project's formulation of [Hsiang and Straume's Conjecture 50](https://arxiv.org/pdf/math-ph/0608060#page=71). The [first-alignment note](docs/FirstAlignment.md) explains why two paths cannot cross. The [existence proof](docs/Existence.md) explains why every lineup is possible. The [Lean statement](ThreeBody/Conjecture50.lean) has concrete planar and spatial versions. Specialists can help check the connection between the paper's sphere and the disk used here.

## Can two launches lead to the same collapse?

Fix the masses, the starting triangle and the motion of the center of mass. Let the bodies meet at a single point without lining up first. This is a *direct collapse*.

**Choose any positive time for the journey. Exactly one set of starting velocities makes the bodies collapse directly at that time.** If you change the triangle or the time a little, the required velocities change continuously. The proof establishes that this launch exists. Finding its numerical values is a separate calculation.

Even without a deadline, two numbers together can identify a direct launch if one exists. They are the total energy and the initial rate of change of the system’s squared size, weighted by mass.

[The proof](docs/DirectCollapse.md) includes the case where the triangle expands before it shrinks. It leaves open how to test an arbitrary launch that may pass through earlier alignments or two-body collisions.

## Why I'm sharing this

I'm Ryan ([`@flyryan`](https://github.com/flyryan)). My expertise is in AI. I'm not a mathematician, and the celestial mechanics in this project is well outside my depth.

I've been using the three-body problem as an informal benchmark. When a new model comes out, I give it the work so far, ask it to find mistakes, and see whether it can get any further. I keep coming back to the same problem because the next model has to deal with the claims the last one left behind.

My experience with AI has given me a pretty good sense of when a model is bluffing. It hasn't given me the expertise to referee a proof in celestial mechanics. That's why I asked for a version that other people could run through a proof checker.

The Euler criterion is the first result from that experiment that I felt was worth putting in front of the wider mathematical community. There was a specific question in the literature, a short argument I could point people to, and a way for someone else to inspect exactly what the computer checked. If there's a mistake in how we've translated the physics into mathematics, or a paper that already settles this, I'd like to know.

## Timeline

* **July 2026.** I designed the test in Codex with `gpt-5.6-sol`, then tried it in ChatGPT. I started with a known figure-eight orbit and asked how much of the motion I could reconstruct from changes in the system’s overall size.
* **September.** I extended the ChatGPT calculations to unknown masses. In Codex, `gpt-6-astra` checked the work and developed a way to follow two bodies through a collision in a plane.
* **November.** With `gpt-6.2-sol` I tested collisions in three dimensions. With `gpt-6.2-astra` I studied seven close passes and the collapse of three unequal masses whose triangle changes shape.
* **December.** I asked `gpt-6.3-astra` to revisit the problem, challenge the proofs and translate them into Lean. That led to the results on straight paths and first alignments.

I chose the questions and asked for checks. The models developed the arguments and wrote the code. The [detailed timeline](docs/Timeline.md) lists the results by date and model.

## What to check first

[The short proof](docs/Euler.md) explains the lower bound and the competing path. [The references](docs/References.md) identify the earlier isosceles result and the question about unrestricted paths.

| Question | Lean declaration |
| --- | --- |
| Does a balanced Euler configuration exist for every ordered positive mass triple? | [`Masses.exists_euler`](ThreeBody/Masses.lean) |
| Does the path obey Newton's equations for the two relative gaps? | [`Masses.newton`](ThreeBody/Newton.lean) |
| Is the comparison really over paths of arbitrary duration? | [`Gaps.Least`](ThreeBody/Physical.lean) |
| What is the criterion for arbitrary masses at any nonnegative energy? | [`Gaps.all_energies`](ThreeBody/Clock.lean) |
| Where does the equal-outer-mass threshold enter? | [`Outer.sharp`](ThreeBody/Symmetric.lean) |
| Can I inspect the path that beats the straight one? | [`Euler.destabilize`](ThreeBody/Necessity.lean) |
| Where is the full first-alignment statement? | [`Shapes.Conjecture50`, `Shapes.planar` and `Shapes.spatial`](ThreeBody/Conjecture50.lean) |
| Do the paths fit together continuously, including at binary collisions? | [`Shapes.planar_foliation` and `Shapes.spatial_foliation`](ThreeBody/DiskHomeo.lean) |
| Can we prescribe the final lineup, even a binary collision? | [`Variational.BasisPair.hit`](ThreeBody/Boundary.lean) |
| Does an intermediate shape determine the journey and elapsed fraction? | [`Shapes.unique_interior`](ThreeBody/History.lean) |
| Does every changing triangle in the stated class reach a line? | [`Motion.first_hit`](ThreeBody/First.lean) |
| Does a direct launch exist for every positive time? | [`direct_time`](ThreeBody/FlightExists.lean) |
| Can two direct collapses use different velocities for the same time? | [`Flight.velocity_unique`](ThreeBody/FlightCompare.lean) |
| How does the launch vary with triangle and duration? | [`launch_graph`](ThreeBody/FlightGraph.lean) |
| Which starting measurements determine both time and velocity? | [`Flight.pair_unique`, `Flight.energy_unique` and `Flight.dilation_unique`](ThreeBody/DirectPair.lean) |
| Can two different shape curves cross before alignment? | [`FirstHit.meet_inside`](ThreeBody/Arc.lean) |
| What if the final alignment is a two-body collision? | [`FirstHit.meet_end`](ThreeBody/Arc.lean) |

With Lean's `elan` toolchain manager installed, run the following from a fresh checkout.

```sh
./verify.sh
```

The script builds the project with pinned dependencies, checks the reported axioms and replays the project's proof declarations with Lean's kernel. [Reproduction details](docs/Verification.md) explain each step.

## What I'd welcome from reviewers

1. Does the definition of admissible, finite-action paths match the free-time question in the cited papers?
2. Is there a prior proof for unrestricted competitors with arbitrary masses, especially at the threshold?
3. Do the normalized triangle coordinates and endpoint conventions capture the intended shape curves in Conjecture 50?
4. Can the position-dependent lower bound be useful for other central configurations?

Please [open an issue](https://github.com/flyryan/three-body-lean/issues) with a reference, counterexample or correction. A check of the theorem statements by someone who works in celestial mechanics would be particularly valuable.

The Lean checks apply to the linked mathematical statements. Review of their physical interpretation, significance and originality is welcome.
