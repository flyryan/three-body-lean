# How the experiment developed

[Project](../README.md) · [Research map](ResearchMap.md) · [Proof checks](Verification.md)

I use this project as a recurring test of AI systems. I give a model a difficult problem and the work that came before it, ask what holds up, and ask it to take the next step. This is an informal benchmark. The models inherited different starting points and had different tools and amounts of time. The timeline describes contributions, without ranking the models.

## What the records show

Dates below use UTC for saved sessions. A date printed on a manuscript is identified as a draft date. Model labels are the identifiers stored with the work. The labels alone cannot settle authorship or mathematical priority.

| Date in 2026 | Model recorded | What happened |
| --- | --- | --- |
| July 16 | `gpt-5.6-sol` at thread level | The earliest three-body request I could verify asked for a prompt with explicit constraints and a test for success. This predates the dedicated project folder. The original per-turn record for that conversation was unavailable. |
| July 16–17 | No model ID in the artifacts | A numerical test followed three equal masses on the [known figure-eight orbit](https://arxiv.org/abs/math/0011268) for just over three periods. A separate exact-arithmetic package examined recovery of a state from the overall size of the system and its derivatives. A draft dated July 16 incorporated that package. |
| September 6 | No model ID in the artifacts | Two packages explored local state and mass identification, special configurations where the usual derivative test fails, and how measurement errors affect recovery. They cite the same input certificate by checksum. |
| September 9 | `gpt-6-astra` | The dedicated project session checked the 41-file inertia-trace manifest. It analyzed the isosceles ambiguity, refined the Euler reconstruction tests, developed a validated forward solver and demonstrated regularized planar binary collisions, including an unequal-mass example. |
| November 18, starting 15:16 | `gpt-6.2-sol` | Developed the generic binary-collision reconstruction argument. Implemented automatic spatial chart selection and tested a 3D binary encounter at a prescribed exact instant. Added bounds on time remaining to triple collapse and compared them with two analytic examples. |
| November 18, starting 17:43 | `gpt-6.2-astra` | Rechecked the solver after a model switch, followed successive asymmetric close encounters and tested unequal-mass collapse while the triangle changed shape. Extended the collapse-velocity work to both signs of the energy and separated advance estimates from certificates computed along a trajectory. |
| November 19 | `gpt-6.2-astra` | Studied two different collapse launches from a single triangle, escape regions in velocity space and the cost of a seven-encounter example. It recorded the limits of deciding an exact outcome from finite measurements. |
| December 12, research | `gpt-6.3-astra` | Developed the direct-collapse argument, the Euler action criterion and a proposed resolution of the first-alignment question. Further work studied simultaneous collision regularization, other possible collapse histories, and which prediction questions depend on an exact equality test. |
| December 12, review and formalization | `gpt-6.3-astra` | A separate conversation questioned the proofs, checked the earlier isosceles result, and developed the Lean library. The formal proof uses its own estimates, including a finite-time bound for the first alignment and a construction by smoothing the gravitational force, with a proof that no earlier collision survives in the limit. See [what Lean actually checks](Verification.md). |

The July evidence is particularly easy to misread. The thread and the files are close in time, but the files do not identify the model that produced them. I have therefore attributed the original prompt request to the recorded thread and described the July mathematics separately.

Two uses of *Euler* also need distinguishing. The September work looked at what one can infer from changes in a system's size near a straight-line solution. The December work asked whether the straight-line solution minimizes action. These are different mathematical questions.

## How the dates were checked

* The July date and model come from the saved thread index and thread metadata. The audit did not find an earlier three-body request in the available indexed conversations.
* From September 9 onward the relevant research turns have individual model labels. Repeated context entries for a single turn were grouped together. The November switch is visible in those records. The current model shown for the whole conversation would give the wrong attribution for the September and November work.
* The records were cross-checked against dated manuscripts, certificate archives and the public Lean source. A model report is evidence for the history of the experiment. The mathematical claims have their own evidence and limitations.
* Raw conversations, credentials, host paths and unrelated workspace material are excluded from the repository. The fingerprints below identify the exact archives inspected. A hash establishes file identity. It does not verify a theorem.

## Archive fingerprints

| Package | SHA-256 | Matching entries in its top-level manifest |
| --- | --- | ---: |
| `figure_eight_three_body_results.zip` | `3579c72caf33bfcfd9b1deeef1fd1067b56d9b7790b097d0d5769e8117fcbd67` | No manifest used |
| `three_body_inertia_jet_audit_bundle.zip` | `6cbf08f12ba16abf7342d273a9755e6aaa663df4f4f82905e3223cbc5f927fe4` | 21 of 21 |
| `three_body_inertia_observability_research_note_bundle.zip` | `19e317f9aac63a742ef4aa52ce97bd4f3b76e6d87ba1ebf105392dc08704437a` | 59 of 59 |
| `inertia_identifiability_20260906.zip` | `9bb5c50bb317bf7ebe7e1fcab6aca50ff6085726d4e247717941912b0c522fb1` | 50 of 50 |
| `three_body_inertia_trace_20260906.zip` | `e25da505385cf6601bb9f9da0290d82652b721b073116a4bd4f3185608f0f5e4` | 41 of 41 |

The July research-note archive contains a byte-for-byte copy of the July audit ZIP. Both September packages identify the same mass-certificate input by SHA-256, `b844a693282ad904ed0bf41f8e488cb2c1393386df7bd50fbf7c9bd94e538591`. These checks establish two concrete links between artifacts. There is no claim that every intermediate file has survived.

## Public verification milestones

* [Euler proof and physical threshold](https://github.com/flyryan/three-body-lean/tree/0e5b0986aa28c19a9b3ab7ec6e1da8f7b009f248) with 19 audited declarations.
* [Finite first contact and uniqueness of the shape history](https://github.com/flyryan/three-body-lean/tree/33efcd3332c01d2bef8eefc7ef061c9ac815e9bb) with 33 audited declarations across both questions.

These snapshots make the distinction between a written proposal and its formal check inspectable over time. The latest proof statements are indexed in [Audit.lean](../Audit.lean).
