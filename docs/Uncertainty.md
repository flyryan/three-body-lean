# What if the starting measurements are uncertain?

[Project](../README.md) · [Technical notes](drafts/README.md#uncertainty-and-probability) · [Forecast examples](Motion.md)

Two predictions sound similar. Where is the third body at noon? Did it enter a particular region at any time before noon? A fast pair can complete many turns between observations. The second question can depend on every one of them.

**These are proposed mathematical results.** They use explicit bounds on the inputs, a specified model for the measurement errors and a stated accuracy. The probability arguments still need independent review.

## How much can a small error matter?

Take the starting velocities that lead to a triple collision at a known time. Change them slightly and ask where the bodies are at that same time.

* [Near a regular launch](drafts/endpoint_phase.md), keeping the initial triangle and energy fixed gives bounded positions. If angular momentum also stays zero, the positions tend to the collision point.
* [Where two launches merge](drafts/merging_endpoint.md), small changes can move bodies arbitrarily far away by that time. A [specific experiment with masses 1, 1 and 10](drafts/ordinary_deadline.md) proposes this effect even along nearby motions that avoid every collision.
* [Across a bounded family](drafts/uniform_prediction.md), the first goal is to estimate how close all three bodies come to one another. A [guaranteed margin from total collision](drafts/family_positions.md) then allows a position forecast over the family. The constants in these cost bounds depend on the chosen family.

## A worked example

A [three-body experiment](drafts/clock_experiment.md) uses a tight pair as a clock. Small differences in its initial speed change how many turns it makes. At 36 observation times a position test rules out some of the possible starting speeds. The nine surviving ranges correspond to nine ways to satisfy a logic problem with five yes-or-no decisions.

The [program](../checks/README.md#the-observation-clock) checks the phase comparisons and separately tries all 32 answers to the logic problem. Both calculations recover the same nine answers. A direct integration checks only the start of the motion. The argument for all later turns uses estimates on the changing orbit. The example starts with extreme length and speed scales. It does not establish the general complexity claim below.

## How much work does a probability take?

[Draft CH](drafts/phase_law.md) studies one observation. For the distributions in the paper it proposes a way to estimate the probability of an event defined by polynomial comparisons, such as a distance being below a threshold. Its cost grows polynomially with the description of the problem and the requested precision.

[Draft CI](drafts/visit_law.md) considers an entire interval. The same type of bound is proposed when a specified measure of expansion is bounded at the observations. In general the algorithm can ask one extra question that counts how many binary strings pass a given test. That single counting step can be expensive.

[Draft CJ](drafts/visit_counting.md) explains why. It encodes a difficult counting problem in the probability of visiting a region over three time units. The target and the requested precision can vary. The argument relies on a numerical estimate in [draft CA](drafts/ordinary_deadline.md). It concerns worst cases, so it does not imply that every individual forecast is expensive.
