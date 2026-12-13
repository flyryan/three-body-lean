# A sharp free-time criterion for Euler ejections

[Read the four-page research note](EulerEjections-v1.pdf) · [LaTeX source](EulerEjections-v1.tex) · [Lean proof guide](../../../docs/Euler.md)

Three masses expand from the same point along a line with fixed distance ratios. Can a path that bends away from the line reach the same final configuration with less action, possibly in a different time?

For positive masses and nonnegative energy, the Euler path minimizes exactly when $8L \leq 9U$, with the two coefficients defined on pages 1 and 2. When this fails, a cheaper path exists even at the original duration. The comparison permits unrestricted spatial competitors in dimension at least two. It concerns motion starting at total collision and provides no continuation law through that event.

## Citation and contributions

Ryan Duff (research direction), *A sharp free-time criterion for Euler ejections*, version 1, December 2026. [Versioned release](https://github.com/flyryan/three-body-lean/releases/tag/euler-ejections-v1).

Ryan Duff directed the research, posed questions and requested validation. OpenAI Codex agents developed the mathematical arguments, wrote and checked the Lean proofs, and drafted the note. The interpretation of the formal statements and their relationship to the literature remain open to independent review. This is a research note with no claim of peer review or priority.

The [pinned Lean source](https://github.com/flyryan/three-body-lean/tree/aec71ef47cbd213332810d35cd7bdab8b07eafe2) contains the comparison in the original ThreeBody namespace. See [Gaps.all_energies](../../../ThreeBody/Clock.lean), [Euler.destabilize](../../../ThreeBody/Necessity.lean) and [Outer.sharp](../../../ThreeBody/Symmetric.lean).

The [CC BY 4.0 license](https://creativecommons.org/licenses/by/4.0/) applies to the research note and its LaTeX source where rights apply. The license does not extend to other files in the repository.
