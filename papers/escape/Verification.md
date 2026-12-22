# What was checked

[Read the paper](Escape.pdf) · [Match the statements](Statements.md) · [Rebuild from source](README.md#reproduce-the-proof)

## Proof scope

The two runs from 21 December 2026 used Lean 4.36.0 on Linux x86-64 and Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The [Lake manifest](lake-manifest.json) pins the full dependency set. No prebuilt project objects are distributed here.

| Inputs through | Proof modules | Diagnostic modules | Total imported | Declared constants |
| --- | ---: | ---: | ---: | ---: |
| 715, ending at [RateBoundAudit](proof/RateBoundAudit.lean) | 3,711 | 715 | 4,426 | 32,154 |
| 720, ending at [PolePairAudit](proof/PolePairAudit.lean) | 3,726 | 720 | 4,446 | 32,261 |

Both completed runs check the larger set. The first row counts its unchanged prefix, with no separate kernel time claimed. The twenty later modules are preliminary algebra for another case. No statement about collinear limiting velocities is inferred from them.

Both scans found **24,905 theorem declarations** through 720. Each scan rejects project axioms and any axiom dependency outside `propext`, `Classical.choice` and `Quot.sound`. The order of these three names is immaterial. The project counts exclude Mathlib and Lean itself.

## Two independent build histories

The two Codex research threads used separate build directories, the same pinned dependencies and different checking drivers. Each extended its own previously checked compilation. Both rechecked input inventories and ran a full fresh kernel replay. Fresh here refers to the replay of imported declarations, not a claim that all compilation took place in a single invocation.

| Run | Earlier build retained | Final extension | Kernel elapsed | Peak RSS |
| --- | --- | ---: | ---: | ---: |
| [Author build](records/author-build.txt) | 4,241 inputs to 672 | 205 | 409.52 s | 5,419,180 KiB |
| [Independent build](records/independent-build.txt) | 4,368 inputs to 697 | 78 | 427.82 s | 5,397,680 KiB |

* The [author root](proof/FlyGroup720.lean) imports precisely [the ordered modules](modules.txt). Its [scan](proof/Scan.lean) enumerates proof modules. See [counts](records/scan.txt) and [replay output](records/author-import.txt).
* The [independent root](records/Review720.lean) starts with exactly the same imports. It also runs the diagnostic using a list expanded to include the 720 diagnostic modules. Their entries all have zero constants. The 3,726 proof counts agree module by module. See [counts](records/independent-scan.txt), [replay output](records/independent-import.txt) and [process timing](records/independent-time.txt).
* The [portable driver](verify.sh) builds from source, rechecks both declaration inventories and replays the combined author root once. The timings above refer to the recorded runs, not a third run of this wrapper. Use a fresh checkout and a clean Lake environment.

## Identifying the sources

The full checkpoint inventories also cover working notes and other development files. Their SHA-256 values identify the original records. The portable lists below cover the exact Lean source subsets in this directory. The two initial modules `Squares` and `Infinity` are under `proof/` here. Their bytes and module names are unchanged.

| Inventory | SHA-256 |
| --- | --- |
| Original checkpoint 715 | `6233641e0748b6931bde0acfa535f71f4cde4f27f6cdf59fbd2e5a3f7c3b3f27` |
| Original checkpoint 720 | `cab6d3b7af481756fa55106d4d9b295f60c7b7e08012fd18631811bc88ed890a` |
| [First 4,426 imported modules](records/sources-715.sha256) | `c052f6676392898aa9fcca44ce9ce0b5f25b7c4649f55d557d0bd0da5f4649e7` |
| [All 4,446 plus the author scan](records/sources-720.sha256) | `57dcb476e57ded50eb10dab00bed7f32a52b3c62a5799d1791578148c9a2fa39` |
| [Author import](proof/FlyGroup720.lean) | `adcd8684547cc184a0c03c97cb8e8083dbd8264580fb8dfa216278db3c7faa34` |
| [Independent import with scan](records/Review720.lean) | `3144fd4ba84ee56fcb56f2c8701427b5f06af0db028c09a439da5ab4713b259c` |

Run `bash verify.sh --inputs` to compare the supplied files with [Sources.sha256](Sources.sha256), verify the import order and test that the first source list is a prefix of the second. For a whole-directory comparison including the paper, run `sha256sum -c SHA256SUMS` or `shasum -a 256 -c SHA256SUMS`. Hashes attest to file identity. The kernel checks the Lean terms, and mathematical review is still needed for the choice and interpretation of the definitions.
