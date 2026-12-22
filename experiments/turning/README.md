# Equal exterior gaps

[Experimental catalogue](../README.md) · [Seven-page paper](../../papers/turning/Turning.pdf) · [Established scope](../../papers/turning/README.md) · [Computational evidence](Computation.md)

**Open question.** In order along the velocity line take consecutive gaps $a,b,a$ with $a,b>0$. Can four bodies with a mass list different from its reversal escape in a turning plane? Assume positive masses and gravity, four distinct collinear limiting velocities, an ordinary orbit containing a future ray and coplanarity at late times. A turn rules out a fixed normal throughout the orbit.

The paper settles the large middle gap case. The material here goes further for some ratios. **An exclusion for every ratio has not been verified.** In particular, a statement about a fixed order of four labels differs from the condition that the masses can be grouped into two equal pairs in some order.

## A finite exceptional set

**Replayed separately.** [LineHorizon.finite](LineHorizon/Finite.lean#L37) provides one nonzero integer polynomial in $b/a$, nonzero at 1. For every ratio outside its real zero set, a turn is possible exactly when the ordered masses have the form $A,B,B,A$. The [quantifiers](LineHorizon/Finite.lean#L15) allow every positive scale and gravity. A [neighborhood of 1](LineHorizon/Finite.lean#L53) works for all the mass lists at once. The argument neither lists the roots nor decides whether any positive root is an exception.

Read [the ratio reduction](LineHorizon/Ratio.lean), [the construction of the polynomial](LineHorizon/Barrier.lean) and [the proof with two exterior variables](LineHorizon/Across.lean). The modular calculations at 31 and 67 have [separate](independent/horizon_check.py) [checks](independent/horizon_hinge.py). The latter also uses the earlier [order-ten tables](../../albouy/Wintner/uneven/masses/spacing/profiles/finite/sites/LineRibbon).

## Zero shear

**Necessary conditions replayed.** [LineApex.tests](LineApex/Apply.lean#L45) derives equations through order eleven under a formal recurrence. [LineGauge.required](LineGauge/Test.lean#L48) starts with the ordered tips $0,2,2+2r,4+2r$ with $r>0$, an order different from its reversal and the hypotheses of `LineZero.Turn`. It yields a normalized mass list and a projective direction satisfying [Accepted](LineGauge/Test.lean#L17). The conditions include positivity, balance, a nonzero moment and the order-eleven tests. An independent mathematical reading of the physical normalization in this last transfer is still due.

**Proposed elimination.** The [draft](Eleven.md) and [reproducible calculations](Computation.md) aim to show that this system has no admissible solution. The missing step is a checked implication covering the entire system, including directions with missing masses, the point at infinity, zero pivots and removal of the boundary factor at degree 14. The numerical and exact tests alone do not supply it.

## Half shear

**Partial.** The [nonzero-shear draft](MirrorSign.md) gives a sign argument for the central family. The [earlier LineSign modules](../../albouy/Wintner/uneven/masses/spacing/profiles/LineSign) are shared with the published work. The [new witnesses](LineSeal), [generator](seal.py) and [direct force checks](review/mirror-site-probes/direct.py) still need the complete chain from a physical turn, all branch and positivity arguments, a joint build and two independent checks. See the [arithmetic tests](Computation.md#half-shear). No general impossibility result is claimed.

## Scope of the checks

Each of the first three roots below had separate builds, axiom scans and two successful fresh replays on matching inputs. Counts include the common base, so they overlap. The scans allowed only `propext`, `Classical.choice` and `Quot.sound`.

| Root and inputs | Modules | Declarations | Named theorems | Second replay |
| --- | ---: | ---: | ---: | ---: |
| [HorizonAudit](HorizonAudit.lean) · [inventory](horizon.sha256) | 1,872 | 30,270 | 11,600 | 1,061.06 s |
| [ApexAudit](ApexAudit.lean) · [inventory](apex.sha256) | 1,824 | 29,829 | 11,398 | 931.23 s |
| [GaugeAudit](GaugeAudit.lean) · [inventory](gauge.sha256) | 1,841 | 30,012 | 11,491 | 890.26 s |

For a separate replay, first follow the [Turning package instructions](../../papers/turning/README.md#replay-the-proof). Save the absolute path of its new `replay.*` directory as `W`. Use Bash with `shasum` and the pinned Lean 4.36.0 toolchain. Start in a writable copy of this directory. The six output directories must all come from that same successful run.

```bash
set -eu
base=$(cd "$W/albouy/Wintner" && lake env printenv LEAN_PATH)
for stage in uneven masses spacing profiles finite sites
do
  dir=$(sed -n 's/^Output directory //p' "$W/$stage.log")
  test -d "$dir"
  base="$dir:$base"
done
export HORIZON_BASE="$base" APEX_BASE="$base"
bash horizon-dev.sh build
bash horizon-dev.sh replay
bash apex-dev.sh build
bash apex-dev.sh replay
export GAUGE_BASE="$(cat .work/apex.latest):$base"
bash gauge-dev.sh build
bash gauge-dev.sh replay
```

Use absolute dependency paths in `base` if your Lake installation emits relative ones. The preserved [base manifest](cluster.sha256) identifies the predecessor used by the research scripts. Use the six-stage package's inventories for the public layout. The exact Lean inputs and earlier check records are the basis of this table. The command sequence above is a reconstruction for this layout.
