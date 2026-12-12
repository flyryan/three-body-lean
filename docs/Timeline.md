# Timeline

[Project](../README.md) · [Research map](ResearchMap.md) · [Lean proofs](Verification.md)

I started this as a way to see how different AI models handle a problem that I can't solve myself. Each time I come back to it, I give the next model what I already have. Some of the most useful answers have come from asking what the previous model got wrong.

## July 16–21, 2026

I asked `gpt-5.6-sol` in Codex to help me write a prompt with clear constraints and a way to tell whether the answer worked.

I took the prompt to ChatGPT. In one conversation I tried following three equal masses around the [figure-eight orbit](https://arxiv.org/abs/math/0011268) for just over three periods. In another I asked ChatGPT to try solving the general problem. That second conversation led to the idea of working backward from measurements of just one quantity, the system's moment of inertia. I saved a set of exact arithmetic checks on July 16 and a longer research note on July 21.

I think I used Pro for the early ChatGPT work, though I can't pin it to a specific version.

## September 6–9

I continued the moment of inertia work in the same ChatGPT conversation. Could I infer the masses too? When could two different sets of starting conditions look the same? How much difference would a small error in a measurement make?

On September 9, I brought the September 6 package into Codex. I asked `gpt-6-astra` to check the calculations and keep going. That led to a closer look at isosceles triangles and straight-line motion, then to a solver that followed unequal masses through a two-body collision in the plane.

## November 18

With `gpt-6.2-sol`, I looked at what a two-body collision reveals about the motion. I asked for automatic coordinate selection in three dimensions, a test at the exact instant of collision and estimates of the time left before all three bodies collapse. I wanted examples with known answers so I could tell whether the estimates worked.

I switched to `gpt-6.2-astra` that day and asked for harder tests. Could we keep track of the error through repeated close passes? Could we follow three unequal masses into a total collision while their triangle changed shape? What if the energy was positive or negative?

## November 19

I kept working with `gpt-6.2-astra` on starting velocities. Two different launches from the same triangle could lead to collapse at different times. I also wanted to know how much computer time to set aside for the [seven-encounter test](ResearchMap.md#4-what-happens-after-repeated-close-encounters) before starting it.

## December 12

I asked `gpt-6.3-astra` to take a fresh look at the whole project. Working backward from triple collapse led to a question about paths that minimize action. This was a different Euler question from the one I'd explored in September. Back then I wanted to reconstruct the motion from its size. Now I wanted to know when staying on a straight line costs the least action.

I started a separate conversation with the same model and asked it to try to break the argument. I sent it [Moeckel's paper](https://par.nsf.gov/servlets/purl/10142537), which already contains the numerical threshold for an important special case. I also asked for a Lean proof so that other people could inspect the assumptions and run the checks themselves.

That review grew into a second formalization about the first time the three bodies line up. I put both on GitHub.

* [Euler criterion](https://github.com/flyryan/three-body-lean/tree/0e5b0986aa28c19a9b3ab7ec6e1da8f7b009f248)
* [Finite first alignment and uniqueness](https://github.com/flyryan/three-body-lean/tree/33efcd3332c01d2bef8eefc7ef061c9ac815e9bb)
* [Existence for every first alignment, including binary collisions](https://github.com/flyryan/three-body-lean/tree/3b9c33f63f3d45191d4598aa9a811d7e21ce289f)

I use UTC for the dates here. I keep the [checksums for the early calculation packages](Archives.md) separately.
