# Three distances at prescribed rates

[Read the six-page paper](PrescribedRates-v1.pdf) · [LaTeX source](PrescribedRates-v1.tex) · [Lean proof](https://github.com/flyryan/three-body-lean/blob/8f22ebf4c446c2d4e28ebf8ebe8129b9c0656002/papers/prescribed/Separated.lean) · [Checksums](SHA256SUMS)

Given the positions of three labelled bodies and the rates at which the distances between them are changing, how many derivatives of the distances determine their entire histories?

For positive masses and gravitational constant, start at three distinct points in space and fix any compatible rates. The least sufficient order over all velocities realizing those data is

| Placement at the observation | Rates of the three distances | Order |
| --- | --- | ---: |
| Collinear | Any compatible rates | 2 |
| Nonequilateral triangle | Any | 3 |
| Equilateral triangle | At least two unequal | 4 |
| Equilateral triangle | All equal | 5 |

The comparison uses the maximal motions defined in Section 2. It recovers the time interval and the three labelled distances, including at binary encounters. At every permitted choice of the data, two motions on the whole real line agree through one order less and differ at the listed order. Their distances have a common positive lower bound growing linearly in absolute time. An individual motion can be distinguished sooner.

## Proof and reproduction

Page 6 maps the proof to the [original Lean 4.36 companion](https://github.com/flyryan/three-body-lean/blob/8f22ebf4c446c2d4e28ebf8ebe8129b9c0656002/papers/prescribed/Separated.lean). The [verification guide](https://github.com/flyryan/three-body-lean/blob/8f22ebf4c446c2d4e28ebf8ebe8129b9c0656002/papers/prescribed/Verification.md) describes the checks and their scope. The comparison and sharpness theorem use neither a general existence assumption nor the separate conditional classification results in that file.

Run `shasum -a 256 -c SHA256SUMS` here to check the two files. To typeset the paper, run `SOURCE_DATE_EPOCH=1797897600 TZ=UTC tectonic PrescribedRates-v1.tex` with Tectonic 0.17.0 and the corresponding TeX bundle.

## Citation and contributions

Ryan Duff (research direction), *Three distances at prescribed rates*, version 1, December 2026. [Versioned release](https://github.com/flyryan/three-body-lean/releases/tag/prescribed-rates-v1).

Ryan Duff directed the research and requested validation. OpenAI Codex agents developed the mathematical arguments, wrote and checked the Lean proofs and drafted the paper. Verification was AI-assisted. There is no claim of human peer review or priority.

This edition preserves the theorem of the [earlier manuscript](https://github.com/flyryan/three-body-lean/blob/8f22ebf4c446c2d4e28ebf8ebe8129b9c0656002/papers/prescribed/Prescribed.pdf), clarifies the triangle construction and positive scale of the example, and adds attribution, licensing and references to prior formalizations in place of the proof-length comparison.

The paper and its LaTeX source in this version are offered under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) where rights apply, without warranties. The licence is limited to these two files. All other repository licensing stays unchanged.
