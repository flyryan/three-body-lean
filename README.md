# When does the straight path win?

**A Lean 4 proof about the Newtonian three-body problem** · [Read the argument](docs/Euler.md) · [Check the proof](docs/Verification.md) · [Sources](docs/References.md)

Imagine three bodies moving apart from a common point. They stay on a line and the ratio of the two gaps stays the same. In celestial mechanics this is an *Euler homothetic ejection*.

Pick a point on that motion and freeze the picture. Could the same three bodies get from the collision to that picture with less action if they bent away from the line? What if they also had as much or as little travel time as they wanted?

**For two equal outer masses, the answer changes exactly when the middle mass is 13.75 times either outer mass.** At that ratio or above, the straight path minimizes action. Below it, there is a cheaper path, even with the original travel time. The proof also gives a criterion for three unequal masses and works at every nonnegative energy. A path here is a candidate in a variational problem. Its action counts both the cost of moving fast and the cost of keeping bodies close.

## Why I'm sharing this

I'm Ryan ([`@flyryan`](https://github.com/flyryan)). My expertise is in AI. I'm not a mathematician, and the celestial mechanics in this project is well outside my depth.

I've been using the three-body problem as an informal benchmark. When a new model comes out, I give it the work so far, ask it to find mistakes, and see whether it can get any further. I keep coming back to the same problem because the next model has to deal with the claims the last one left behind.

My experience with AI has given me a pretty good sense of when a model is bluffing. It hasn't given me the expertise to referee a proof in celestial mechanics. That's why I asked for a version that other people could run through a proof checker.

The Euler criterion is the first result from that experiment that I felt was worth putting in front of the wider mathematical community. I found a specific question in the literature, a short argument I could point people to, and a way for someone else to inspect exactly what the computer checked. If there's a mistake in how we've translated the physics into mathematics, or a paper that already settles this, I'd like to know.

### How the project got here

- **September 2026.** The first evidence package, dated September 6, asked how much of a three-body state could be reconstructed from a single measurement of the system's size over time. The September work also explored what happens when two bodies collide.
- **November 2026.** The focus shifted to which starting velocities lead to triple collapse and how hard it is to certify a trajectory through repeated close encounters.
- **December 2026.** Working backward from triple collapse led to a different question. Which motions starting at collision minimize action? That led to the Euler criterion here.

Those dates come from the project materials. I don't have a reliable model-by-model record for every step. AI systems developed the argument, wrote the Lean code and helped prepare these notes. I chose the problem, directed the iterations and asked for independent checks. This repository covers the result described here. The earlier computational experiments are background.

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

With Lean's `elan` toolchain manager installed, run the following from a fresh checkout.

```sh
./verify.sh
```

The script builds the project with pinned dependencies, checks the reported axioms and replays the project's proof declarations with Lean's kernel. [Reproduction details](docs/Verification.md) explain each step.

## What I'd welcome from reviewers

1. Does the definition of admissible, finite-action paths match the free-time question in the cited papers?
2. Is there a prior proof for unrestricted competitors with arbitrary masses, especially at the threshold?
3. Can the position-dependent lower bound be useful for other central configurations?

Please [open an issue](https://github.com/flyryan/three-body-lean/issues) with a reference, counterexample or correction. A check of the theorem statements by someone who works in celestial mechanics would be particularly valuable.

This result concerns one family of motions. It does not solve the general three-body problem, predict an arbitrary triple collision, or choose a physical continuation through one. Lean checks the stated mathematics. Priority and interpretation remain open for review.
