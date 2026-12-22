# Earlier working materials

[Experimental catalogue](../README.md) · [Papers and proof packages](../../papers/README.md) · [Simplified guide](../../guide/START-HERE.md)

**Archive status.** Treat every item here as an unvalidated working version. The archive checks cover byte integrity and the recovery of shared files. Original notes may report checks of a particular calculation or state proposed theorems as goals. The six collections do not share a single set of hypotheses, notation or dependencies. Use the linked current statements to see exactly what was checked.

The ZIP files hold 4,447 distinct items. The indexes give 3,229 more paths by reference, for 7,676 paths in all. Each index lists the original logical path, where to find its contents, and the SHA-256 of the public copy. A ZIP by itself contains only the items marked `self`.

## Collections

| Source bundle | Browse the inventory | What the files contain and how to interpret them |
| --- | --- | --- |
| [Mechanics](mechanics.zip) | [545 paths](index/mechanics.tsv) | Inertia reconstruction, collision and escape estimates, series, interval algorithms, surveys and model data. Numerical bounds have specific initial data, time horizons and error assumptions. Check these before comparing a benchmark with a theorem. Some inputs are shared with the [calculation suite](../../checks). |
| [Manuscripts](manuscripts.zip) | [85 paths](index/manuscripts.tsv) | Early studies of collisions, braids, direct prediction, inference, collapse and invariant sets, plus working four-body papers. Includes editable TeX and 15 figures. Older wording and references may have changed. Use the [current paper list](../../papers/README.md) for citations. |
| [Validation experiments](validation.zip) | [975 paths](index/validation.tsv) | Arithmetic controls, trial Lean witnesses and independent comparisons for passages, oblique configurations, power estimates, escape and the Burrau example. A witness depends on the corresponding recurrence and on its test range. There is no collective replay of these variants. |
| [Turning planes](turning.zip) | [1](index/turning-1.tsv) · [2](index/turning-2.tsv) · [3](index/turning-3.tsv) of 2,997 paths | Earlier proofs, signed examples, coefficient tables and generators for changing planes. Restrictions on ordered masses, paired lists and gap ratios differ. See the [formal statements and missing cases](../turning/README.md) for the later work. |
| [Escape and polynomial identities](escape.zip) | [1](index/escape-1.tsv) · [2](index/escape-2.tsv) of 2,327 paths | Intermediate arguments, probes, sign checks and test programs for polynomial identities, rank and velocity choices. The [paper and verification](../../papers/escape/README.md) cover a specific noncollinear case. [The collinear extension](../escape/README.md) remains provisional. |
| [Alternative proofs](reductions.zip) | [747 paths](index/reductions.tsv) | Trial replacements, generators, comparisons of dependency counts and earlier drafts. Some rely on explicit extra assumptions. Use the [individual reviews](../shorter-proofs/README.md) and [patch table](../shorter-proofs/Patches.md) before considering any comparison. The alternatives have not been integrated. |

## Recover the indexed files

Use a trusted checkout of the same commit and Python 3.10 or later. From the repository root run

```sh
(cd experiments && shasum -a 256 -c SHA256SUMS)
python3 -B experiments/archive/restore.py
```

The [reader](restore.py) checks the six internal inventories and every path in the indexes. It reads `repo/` entries from this checkout and other references from the named collection. To also write the six trees, choose a new directory in a trusted parent.

```sh
python3 -B experiments/archive/restore.py --output ../working-mathematics
```

This creates ordinary files without executing them. It reconstructs the indexed paths, including the shared sources. Original programs sometimes depend on older package layouts, generated data, libraries or commands. Inspect their inputs and output paths before using them. The manuscripts use the `studies` and `figures` directories side by side.

## Editorial scope

The collections retain mathematical source, explanatory text and selected calculation data. Prose notes are plain text so that citations of older file layouts are visible as historical references. Some administrative passages and paths have been removed. Figures, superseded examples and failed approaches serve to explain the development. The archive omits build products, transient copies, host records and correspondence. It supplies neither a build environment nor proof that every proposed step works.
