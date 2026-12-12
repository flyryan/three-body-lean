# Timeline

[Project](../README.md) · [Research map](ResearchMap.md) · [Lean verification](Verification.md) · [Calculation packages](Archives.md)

## 2026

**July 16 · Codex, `gpt-5.6-sol`**<br>
Design of the test prompt and ways to check an answer.

**July 16–21 · ChatGPT**<br>
Simulation of the [figure-eight orbit](https://arxiv.org/abs/math/0011268). Exact arithmetic tests of what changes in the system’s [overall size](ResearchMap.md#5-how-much-can-one-measurement-reveal) reveal about its motion.

**September 6 · ChatGPT**<br>
Extension to unknown masses, different starting states that give the same measurements, and the effect of measurement errors.

**September 9 · Codex, `gpt-6-astra`**<br>
Checks of the earlier calculations, reconstruction for symmetric and collinear motion, and a solver for a [two-body collision in the plane](ResearchMap.md#3-can-we-predict-through-a-collision).

**September 9 · Gemini text-to-speech**<br>
Narration of the explainer about measuring the system’s size.

**November 18 · Codex, `gpt-6.2-sol`**<br>
Three-dimensional collision tests, including positions at the instant of collision, and estimates of time remaining before total collapse.

**November 18–19 · Codex, `gpt-6.2-astra`**<br>
Error bounds through [seven close passes](ResearchMap.md#4-what-happens-after-repeated-close-encounters), unequal masses collapsing while changing shape, and tests of starting velocities at different energies.

**December 12 · Codex, `gpt-6.3-astra`**<br>
Direct collapse, action along straight paths, first alignment, and calculations for a family of starting velocities. Direct-launch proofs for prescribed time, energy or inward dilation, including multiple launches at energies just below zero. Separate proof review and Lean formalization of direct collapse, first alignment, the action criterion, [tests on supplied velocities](StartingData.md) and [parts of the seven-pass calculation](Seven.md). Proofs about [measurements of size and recovery from missing encounter data](Measurements.md) and [the conditional search budget](EncounterBudget.md).

## Lean proofs

* [Euler action criterion](https://github.com/flyryan/three-body-lean/tree/0e5b0986aa28c19a9b3ab7ec6e1da8f7b009f248)
* [Finite first alignment and uniqueness](https://github.com/flyryan/three-body-lean/tree/33efcd3332c01d2bef8eefc7ef061c9ac815e9bb)
* [Existence for every first alignment, including binary collisions](https://github.com/flyryan/three-body-lean/tree/3b9c33f63f3d45191d4598aa9a811d7e21ce289f)
* [Continuous map of the entire shape disk](https://github.com/flyryan/three-body-lean/tree/ae057bebb570454cb20c74bfc4bcf713c158de8e)
* [Direct collapse and the two-measurement uniqueness theorem](https://github.com/flyryan/three-body-lean/tree/e44e0741bbdbfa4a0c149c9392578d21f7526691)
* [Existence and continuity of the direct launch at any positive time](https://github.com/flyryan/three-body-lean/tree/6fcedf68f91e4022a6389a05d2cd74867067b7c7)
* [Unique launches at nonnegative energy and multiple launches just below zero](https://github.com/flyryan/three-body-lean/tree/0ad66126af17c7b7b8039aeee1be914770c18751)
* [Direct launches in all three physical positions and velocities](https://github.com/flyryan/three-body-lean/tree/eafcec2cb1fa0987cedd016ff27513fb03510aaf)
* [First lineups defined by side lengths for arbitrary equal masses and gravity](https://github.com/flyryan/three-body-lean/tree/6d6103d437179c68246c8d7a34cdfd3ce3c2cf57)
* [Interval checks and a conditional count for seven close passes](https://github.com/flyryan/three-body-lean/tree/2cd926fa2d2659f0408601234b6eb8dea1896e0e)
* [Tests on starting velocities, collision times and the effect of rounding](https://github.com/flyryan/three-body-lean/tree/7729b29cb4f1058aa5268e9645d05cec0d1dc276)
* [Uniqueness from two measurements of direct collapse, conditional recovery and search costs](https://github.com/flyryan/three-body-lean/tree/a13ac8a3e4607c41ef988d5383b04cd0ac18a960)
