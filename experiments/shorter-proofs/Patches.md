# Alternative changes to the main library

[Status and other proofs](README.md) · [Inventory, affected paths and checks](comparisons.json) · [Earlier source variants](../archive/README.md)

**Unapplied.** These are alternatives to one another. Many edit the same source, audit and index entries. Pick one for a disposable checkout. The contact series and their coefficient proofs use the original normalization and hypotheses at the base revision.

All 23 passes of `git apply --check --whitespace=error-all` succeeded individually at both [the authoring base](https://github.com/flyryan/three-body-lean/tree/33fb2df79e2735b10bd5cc2e5a9127f01dfde441) and [the release base](https://github.com/flyryan/three-body-lean/tree/e8e367d6e173816caf75ca6ff7b652ffd877c442). This tests patch context only. No diff in this table has a confirmed joint fresh replay or is included in the main library build.

* **Ordinary checks** mean selected files were elaborated with existing dependencies and compared with earlier declarations.
* **Component checks** mean the parts were examined separately. They can miss changes in how a later file uses an earlier one.
* **Compatibility only** means statements and local examples were checked. The replacement modules as a whole remain unverified.

| Proposal | Changed paths | Evidence | What changes |
| --- | ---: | --- | --- |
| [Boundary](patches/Boundary.patch) | 23 | Component checks | Endpoint derivatives, passage through exceptional points and first alignment. Overlaps Join. |
| [Centre](patches/Centre.patch) | 6 | Ordinary checks | Derive the rest-frame speed bound from the general estimate. |
| [Chapter](patches/Chapter.patch) | 20 | Component checks | Reorganize the mass and order conventions for contact coefficients. No proof shortening claimed. |
| [Collection](patches/Collection.patch) | 159 | Component checks | Largest proposal. Joint readback of the links, names and one overlapping change. No end-to-end build. |
| [Combined](patches/Combined.patch) | 41 | Ordinary checks | Group the mechanics edits. Comparison of 443 public types and 79 definition bodies found no difference. |
| [Contacts](patches/Contacts.patch) | 2 | Ordinary checks | Compare regularized data at a contact in the spatial theory. |
| [Cubic](patches/Cubic.patch) | 9 | Ordinary checks | Integrate an inverse cube once in the estimates for a departing body. |
| [Curve](patches/Curve.patch) | 3 | Ordinary checks | First-alignment argument in Conjecture50. |
| [Cyclic](patches/Cyclic.patch) | 19 | Ordinary checks | Use cyclic relabeling to reduce three binary cases to one. |
| [Deficit](patches/Deficit.patch) | 11 | Ordinary checks | One nonnegative remainder sum for the minimum of the binding potential and the equality case. |
| [Edge](patches/Edge.patch) | 1 | Ordinary checks | Calculate the spatial potential gradient edge by edge. |
| [Factors](patches/Factors.patch) | 14 | Ordinary checks | A two-by-three factorization for ten coefficient identities, including zero factors. |
| [Fate](patches/Fate.patch) | 15 | Ordinary checks | Consequences of equal distances for signal histories. This edit is separate from the new direct comparison in Fate/. |
| [Germ](patches/Germ.patch) | 39 | Ordinary checks | Recover the inertia derivatives from equality on a neighborhood of a collision. |
| [Initial](patches/Initial.patch) | 17 | Ordinary checks | Right derivatives at a launch from rest. |
| [Intervals](patches/Intervals.patch) | 9 | Ordinary checks | Use connected intervals in existence and continuation arguments. |
| [Near](patches/Near.patch) | 10 | Ordinary checks | Move the observation time from an ordinary instant to contact. |
| [Piece](patches/Piece.patch) | 2 | Ordinary checks | Shorter argument on regular pieces of the motion. |
| [Puncture](patches/Puncture.patch) | 9 | Ordinary checks | Pass derivatives through isolated exceptional times. |
| [Recurrence](patches/Recurrence.patch) | 27 | Component checks | Replace repeated coefficient proofs by a recurrence with local simp rules. Earlier interfaces were reused for later rows. |
| [United](patches/United.patch) | 88 | Component checks | Mechanics, contact germs and coefficient factorization together. Cross-component imports still need a joint check. |
| [Visits](patches/Visits.patch) | 10 | Ordinary checks | Use the last visit to control subsequent momentum. |
| [Witness](patches/Witness.patch.gz) | 117 | Compatibility only | Generate two exterior estimates from one polynomial rule. Full elaboration stopped at memory limits. |

## How to read the largest comparison

The [Collection proposal](patches/Collection.patch) edits 113 Lean proof modules. It reduces the count of nonblank lines in named proof bodies from 4,629 to 2,955 plus 216 lines of shared tactics and registrations. Combined text and link checks covered 22,025 names and 850 links in that candidate. The ordinary checks covered the constituent edits and 79 direct consumers. The coefficient chain still needs a clean build in order. Line counts measure source length and say nothing about the time or memory needed for verification.

The [Witness proposal](patches/Witness.patch.gz) is compressed because it changes large generated expressions. The comparison covered 468 types, 341 definitional checks and 127 unchanged theorem texts. It did not establish that the two replacements compile in full.

## Recheck a proposal

From the root of this checkout, for example, `git apply --check --whitespace=error-all experiments/shorter-proofs/patches/Collection.patch` checks the diff without applying it. For the compressed proposal pipe `gzip -dc experiments/shorter-proofs/patches/Witness.patch.gz` into `git apply --check --whitespace=error-all -`.

Before adoption, re-evaluate the definitions and hypotheses, rebuild every changed file and its consumers, regenerate the affected audit and navigation, check the complete project and independently replay the final sources. Combining two proposals would require a new comparison on the resulting tree.
