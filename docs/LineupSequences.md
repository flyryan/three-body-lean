# Can three bodies line up in any order?

[Project](../README.md) · [General argument](drafts/exact_syzygies.md) · [Two specific systems](drafts/exact_words_check.md) · [Run the checks](../checks/README.md#checking-prescribed-lineups) · [First alignment in Lean](FirstAlignment.md)

**Two research drafts propose that any sequence of lineups can occur.** One covers a range of masses. The other gives a computer-assisted argument for two specific systems. Both need independent review. Lean covers a [different question about the first lineup](FirstAlignment.md).

For [zero angular momentum](PeriodicMotion.md), the proposal allows extra crossings that cancel. A [separate construction at angular momentum 2/5](drafts/word_clearance.md) prescribes every crossing and keeps each pair a positive distance apart.

## What counts as the same sequence?

Label the bodies 1, 2 and 3. Each time they lie on one straight line, write down the label of the body in the middle. Astronomers call a lineup a *syzygy*.

Consider two records.

* In **1 2 3**, body 2 is in the middle once.
* In **1 2 2 2 3**, it takes the middle position three times in a row.

A rule used to classify orbits lets us delete adjacent pairs of identical labels. Deleting two of the three 2s makes the two records agree. The second motion still has two extra lineups.

Moeckel and Montgomery proved a realization theorem for these **reduced** records. Their construction could introduce runs of extra lineups. In [Question 4 on page 17](https://arxiv.org/pdf/1412.2263#page=17) they ask whether all extra repeats can be avoided for a specified class of periodic motions. The same question also asks how far those motions can stay from triple collision. The examples below come extremely close to it. See also the [published paper](https://doi.org/10.1088/0951-7715/28/6/1919).

## A proposed result for a range of masses

For equal or nearly equal masses, [the first draft](drafts/exact_syzygies.md#statement) proposes that we can prescribe the entire sequence, including any repeats we want to keep.

The motion is planar, bounded and free of collisions. Fix a negative energy and a sufficiently small **nonzero** angular momentum of either sign. The proposed upper limit on its magnitude depends on the physical parameters and works for all sequences at once.

* An infinite record extending into both past and future would occur exactly as specified.
* For a repeating block of even length, the positions and velocities would return after that block up to a common rotation. For an odd-length block the construction uses two copies. Each crossing reverses the orientation of the triangle.
* For more unequal masses the argument gives a test for which labels it can use. An ordering qualifies when its Euler configuration satisfies $`8\lambda_i>9U_i`$. The [technical statement](drafts/exact_syzygies.md#statement) defines both quantities. The construction makes no claim that an excluded label is impossible in other orbits.

Even if the argument holds, a sequence may have many realizations. It supplies no general recipe for predicting the sequence from a measured set of velocities.

## How the general argument works

1. **Make one crossing.** Start with two idealized arcs. One leaves a triple collision and reaches a line for the first time. Run the other backward. The draft varies their shapes and durations to [match both position and velocity at the line](drafts/exact_syzygies.md#a-nonzero-degree-for-one-letter). This would produce a segment containing exactly one crossing with the chosen middle body.
2. **Join neighboring segments.** The idealized ends meet at triple collision, where Newton’s equations become singular. The draft replaces each such join with a [close pass at small angular momentum](drafts/exact_syzygies.md#passing-from-one-letter-to-the-next). All three bodies stay distinct and the triangle must keep the same orientation throughout the join.
3. **Fit the whole sequence.** Changing one join affects its neighbors. The proposed [simultaneous matching argument](drafts/exact_syzygies.md#a-word-of-arbitrary-length) needs the same margin of error for four letters and for four million. That uniform margin would allow limits of longer repeating blocks to give infinite records.

## Could we keep the starting triangle fixed?

Put the bodies at three fixed points. **Can changing just the starting velocities produce any desired future sequence?** Two arguments address this question.

**Any starting triangle, with restrictions on energy and angular momentum.** Take equal or nearly equal masses. The [fixed-position argument](drafts/exact_syzygies.md#prescribing-the-starting-positions-as-well) starts with any three points that do not lie on one line. For each allowed energy and sufficiently small nonzero angular momentum, it proposes **at least two launches for each future sequence**. With more unequal masses, the same argument uses the restricted set of labels described above.

The allowed energies lie strictly between the lowest energy of a direct collapse from that triangle and zero. The [negative-energy guide](NegativeEnergy.md) explains how two direct collapses can have the same energy. The draft uses those motions to build two different ways into the requested sequence. The resulting trajectories would avoid collision.

**Two explicit systems.** The [computer-assisted argument](drafts/exact_words_check.md) gives a way to compute one launch in a particular range. The claimed uniqueness applies within that range.

One system uses equal masses. The other uses masses in the ratio 24 to 25 to 26. Each triangle is very close to equilateral, but all three sides differ in length. The construction uses extremely small nonzero angular momentum and requires exact initial velocities.

For example, suppose the first five lineups must read **3 1 1 2 3**. The draft proposes a launch that places body 1 in the middle twice in succession, then moves on to 2 and 3. The same construction would work for any continuation, even one that never repeats. Different continuations can require slightly different launches.

**What can be checked on a computer?** Each crossing has three choices of middle body and two possible orientations of the triangle before it crosses. The [calculation](../checks/README.md#checking-prescribed-lineups) bounds those six cases in each system. It also checks how much the neighboring pieces can change. The [infinite-sequence argument](drafts/exact_words_check.md#coding-uniqueness-and-instability) must show that those pieces always fit together.

A [related draft about size readings](SizeRecords.md#one-number-every-six-time-units) asks whether a single measurement at fixed times can also follow any three-symbol record. It uses some extra crossings to adjust the timing.

## What needs independent review

* In the [fixed-position construction](drafts/exact_syzygies.md#prescribing-the-starting-positions-as-well), does matching the first crossing preserve the exact starting triangle and keep the two velocity families apart for every continuation?
* In the two specified systems, do the [bounds on each piece](drafts/exact_words_check.md#a-local-certificate-that-works-for-all-words) imply a contraction for the whole sequence? Does [fixing the initial positions](drafts/exact_words_check.md#a-common-starting-triangle) preserve the required margin?
* Can the matching argument for a single crossing rule out all unwanted boundary cases, including two bodies meeting on the line?
* Does the [two-ended construction](drafts/spin_matching.md) actually control both joins at once, continuously and uniformly in the two outer arcs? Can any extra alignment enter during the close pass?
* Does the passage to an infinite record retain positive gaps in time between consecutive crossings and keep the bodies apart for each fixed nonzero angular momentum?

The [Lean theorem on first alignment](FirstAlignment.md) starts at a triple collision with equal masses and zero energy. It identifies one history of shapes up to the first lineup. The construction here uses a different energy, a nonzero angular momentum and a sequence of crossings.

## What this means for a triple collision

A separate [matching argument](drafts/spin_matching.md#a-matching-theorem) fixes an incoming collapse and an outgoing motion with the same energy and the same limiting labeled shape and orientation. It proposes that ordinary motions with smaller and smaller angular momentum can approximate the two arcs together. At an equilateral limit there would be two free parameters in the outgoing motion, and at a straight limit there would be one.

That would explain why approximating a triple collision by near misses might still leave many possible departures. Each approximate motion avoids triple collision. The point-mass equations remain singular at an exact meeting of all three bodies.
