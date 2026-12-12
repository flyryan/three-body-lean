# Three bodies under gravity

[Research map](docs/ResearchMap.md) · [Euler proof](docs/Euler.md) · [First alignment](docs/FirstAlignment.md) · [Existence proof](docs/Existence.md) · [Project history](docs/Timeline.md) · [Verify in Lean](docs/Verification.md) · [Literature](docs/References.md)

If I tell you where three bodies are and how fast they are moving, can you tell me where they will be later? What if two of them hit each other along the way? What if all three fall into the same point?

## How close are we to a general solution?

**We can make precise predictions in some very difficult cases. We still lack a practical guarantee for arbitrary starting conditions.** In one test the bodies passed close to each other seven times in twelve units of time. The closest pair came within 0.00853 units. Two calculations using different step sizes agreed on all seven encounters. Their checks used the computed paths. We still want to know in advance how much work a reliable answer will take.

A [convergent series solution](docs/ResearchMap.md#what-already-existed) has existed for over a century when the system has nonzero total angular momentum. Getting useful answers efficiently, deciding whether all three bodies will collide and describing what happens at the final instant are different problems. A prediction *after* total collision would also require a physical rule for what comes out.

The [plain-language research map](docs/ResearchMap.md) covers all six lines of work, with the seven-encounter input and results, examples of what can go wrong and the remaining gaps.

| Question | Evidence in this repository |
| --- | --- |
| When does a straight expansion minimize action? | [Lean proof and short argument](docs/Euler.md) |
| Can every first lineup be reached, and does it determine the whole earlier shape history? | [Lean proof for zero-energy ejections](docs/FirstAlignment.md) |
| Which starting velocities lead to total collapse? | [Proposed theorems and examples](docs/ResearchMap.md#2-can-we-work-backward-from-triple-collapse) |
| Can we predict through a two-body collision or many close encounters? | [Method and computational results](docs/ResearchMap.md#3-can-we-predict-through-a-collision) |
| Can measurements of overall size reveal the original triangle and velocities? | [Local recovery and its limits](docs/ResearchMap.md#5-how-much-can-one-measurement-reveal) |
| When is exact knowledge of the starting numbers necessary? | [Questions about decidability](docs/ResearchMap.md#6-which-questions-might-require-more-information) |

## When does the straight path win?

Imagine three bodies moving apart from a common point. They stay on a line and the ratio of the two gaps stays the same. In celestial mechanics this is an *Euler homothetic ejection*.

Pick a point on that motion and freeze the picture. Could the same three bodies get from the collision to that picture with less action if they bent away from the line? What if they also had as much or as little travel time as they wanted?

**For two equal outer masses, the answer changes exactly when the middle mass is 13.75 times either outer mass.** At that ratio or above, the straight path minimizes action. Below it, there is a cheaper path, even with the original travel time. The proof also gives a criterion for three unequal masses and works at every nonnegative energy. A path here is a candidate in a variational problem. Its action counts both the cost of moving fast and the cost of keeping bodies close.

## What happens when the triangle changes shape?

The same project led to a second question. Imagine three equal masses flying apart from a common point at zero energy. They make a triangle that changes shape. Will they eventually line up? Could two different triangle histories arrive at the same first alignment?

**Every possible first lineup is reached, and each determines one earlier shape history.** That includes a lineup in which two bodies collide. Keep the labels fixed and choose a starting orientation. Measure time as a fraction of the journey to the first lineup. A single intermediate shape also tells you which journey you are on and how far through it you are.

This is the project's formulation of [Hsiang and Straume's Conjecture 50](https://arxiv.org/pdf/math-ph/0608060#page=71). The [first-alignment note](docs/FirstAlignment.md) explains why two paths cannot cross. The [existence proof](docs/Existence.md) explains why every lineup is possible. The [Lean statement](ThreeBody/Conjecture50.lean) has concrete planar and spatial versions. Specialists can help check the connection between the paper's sphere and the disk used here.

## Why I'm sharing this

I'm Ryan ([`@flyryan`](https://github.com/flyryan)). My expertise is in AI. I'm not a mathematician, and the celestial mechanics in this project is well outside my depth.

I've been using the three-body problem as an informal benchmark. When a new model comes out, I give it the work so far, ask it to find mistakes, and see whether it can get any further. I keep coming back to the same problem because the next model has to deal with the claims the last one left behind.

My experience with AI has given me a pretty good sense of when a model is bluffing. It hasn't given me the expertise to referee a proof in celestial mechanics. That's why I asked for a version that other people could run through a proof checker.

The Euler criterion is the first result from that experiment that I felt was worth putting in front of the wider mathematical community. There was a specific question in the literature, a short argument I could point people to, and a way for someone else to inspect exactly what the computer checked. If there's a mistake in how we've translated the physics into mathematics, or a paper that already settles this, I'd like to know.

### What the model records show

| 2026, UTC | Recorded model | Work in this project |
| --- | --- | --- |
| July 16 | `gpt-5.6-sol`, thread metadata | Earliest verified request to design a three-body test with explicit success criteria. |
| July 16–17 and September 6 | No model named in the saved packages | Figure-eight simulation, recovery of a state from size measurements and exact arithmetic checks. |
| September 9 | `gpt-6-astra` | Audited the evidence, investigated ambiguity in the measurements and tested a solver through two-body collisions in a plane. |
| November 18 | `gpt-6.2-sol` | Reconstruction at a two-body collision, a spatial solver and bounds on the time to total collapse. |
| November 18–19 | `gpt-6.2-astra` | Changing-shape collapse with unequal masses, possible starting velocities and repeated close encounters in space. |
| December 12 | `gpt-6.3-astra` | Direct collapse, the Euler criterion, first alignment and a simultaneous treatment of all possible colliding pairs. A separate session with the same model reviewed the claims and wrote the Lean proofs. |

I chose the questions, directed the work and requested checks. AI systems developed the arguments, wrote the code and helped prepare these notes. The [timeline and evidence](docs/Timeline.md) explain how the dates were verified, which model changes are recorded for individual turns, and why the July files are listed separately.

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
| Can we prescribe the final lineup, even a binary collision? | [`Variational.BasisPair.hit`](ThreeBody/Boundary.lean) |
| Does an intermediate shape determine the journey and elapsed fraction? | [`Shapes.unique_interior`](ThreeBody/History.lean) |
| Does every changing triangle in the stated class reach a line? | [`Motion.first_hit`](ThreeBody/First.lean) |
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
