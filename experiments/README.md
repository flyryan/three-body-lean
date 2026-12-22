# Experimental mathematics

[Project](../README.md) · [Papers and checked packages](../papers/README.md) · [Mathematical guide](../guide/START-HERE.md) · [Earlier drafts and sources](archive/README.md) · [Checksums](SHA256SUMS)

These are working arguments and source files. They sit outside the main Lean build. Each link below gives hypotheses, evidence and the remaining question. A successful check of one step leaves the rest of the argument open.

## Where to start

| Question | Available evidence | What remains open |
| --- | --- | --- |
| [Can a four-body plane turn with equal exterior gaps?](turning/README.md) | [A finite exceptional set](turning/README.md#a-finite-exceptional-set) and [necessary equations for zero shear](turning/README.md#zero-shear) had separate Lean replays. [CPU and GPU calculations](turning/Computation.md) test eliminations and signs. | The exclusion at all positive ratios, both shear cases, and the link between the remaining physical and polynomial conditions. |
| [Can the three-body escape argument cover collinear limiting velocities?](escape/README.md) | [Steps 721–755](escape/Steps.md) passed development checks. [Residue tests](escape/Computations.md) include examples where one test loses information. | The extension needs a combined audit, fresh replay and independent verification. The [paper](../papers/escape/Escape.pdf) requires a noncollinear, nonequilateral limiting triangle. |
| [Which parts of the distance and inertia proofs can be shortened?](shorter-proofs/README.md) | Separate comparisons, [23 unapplied changes](shorter-proofs/Patches.md) and [an earlier replay with additional premises](shorter-proofs/README.md#triples). | Changes overlap. The [final-motion argument](shorter-proofs/README.md#final-motion) is incomplete. A comparison of proof lengths says nothing about the truth of a stronger statement. |
| [How did the arguments develop?](archive/README.md) | Six indexed collections of draft manuscripts, exact examples, numerical studies, generators, alternative Lean sources and tests. | Historical sources have different assumptions and layouts. Only the explicitly identified versions have the checks stated in this catalogue. |

## How to read the evidence

* **Replayed** means a specific formal statement was built and checked again in the Lean kernel. Its assumptions still have to be justified in each application.
* **Development** or **ordinary check** means selected files elaborated in their original environment. The page for each experiment records any additional checks.
* **Calculation** means a specified arithmetic test. A finite grid alone cannot decide a claim about all real parameters.
* **Draft**, **unapplied** and **discarded** identify proposed steps, alternative edits and failed attempts. A discarded calculation is kept to document a particular error.

Use a separate checkout or a new output directory for each experiment. In particular, several alternatives introduce different declarations with identical Lean names. Do not add this tree to the main library search path.

To check the publication copies, run `shasum -a 256 -c SHA256SUMS` in this directory. The [archive instructions](archive/README.md#recover-the-indexed-files) also check all references to files shared with the rest of the repository.
