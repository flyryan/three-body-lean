#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"

case "${1:-}" in
  --offline) ;;
  "")
    imports=()
    while IFS= read -r mod; do
      imports+=("$mod")
    done < <(sed -n 's/^public import \(Mathlib[.][A-Za-z0-9_.]*\)$/\1/p' ThreeBody/*.lean | sort -u)
    lake exe cache get "${imports[@]}"
    ;;
  *) echo 'Usage: ./verify.sh [--offline]' >&2; exit 2 ;;
esac

lake build ThreeBody
# Lean wraps long lists of axioms at spaces. Join continuation lines
# before the exact comparison, preserving every dependency and name.
audit="$(lake env lean Audit.lean | awk '
  NR > 1 && substr($0,1,1) != " " { print "" }
  { printf "%s", $0 }
  END { print "" }
')"
printf '%s\n' "$audit"
# Pin the name and exact axiom set for every declaration.
expected="$(grep -c '^#print axioms ' Audit.lean)"
test "$expected" -gt 0
reports="$(awk 'BEGIN {
  smaller["Crossings.normal_reached"] = ""
  smaller["Space.Steps.twenty_tight"] = ""
  smaller["Space.Arithmetic.Circuit.map_row_comp"] = ""
  smaller["Space.Arithmetic.Circuit.symbolic_bin"] = ""
  smaller["Crossings.Erases.right"] = ""
  smaller["Crossings.Erases.left"] = ""
  smaller["Crossings.Erases.append"] = ""
  smaller["Crossings.Erases.sandwich"] = ""
  smaller["Crossings.Erases.even"] = ""
  smaller["Crossings.Erases.odd"] = ""
  smaller["Crossings.Reduced.tail"] = ""
  smaller["Crossings.reduced_push"] = ""
  smaller["Crossings.normal"] = ""
  smaller["Space.Horizon.Shared.Driver.build_line"] = ""
  smaller["Space.Horizon.Shared.cut_cost"] = ""
  smaller["Space.Horizon.Shared.Cache.only_page"] = ""
  smaller["Space.Newton.clear_positive"] = ""
  smaller["Space.Newton.Radix.All3.map"] = ""
  smaller["Space.Newton.Radix.All3.pick"] = ""
  smaller["Space.Tidal.Passage.Individual.another"] = ""
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.Sim.divide"] = ""
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.seed_sim"] = ""
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.Sim.choose"] = ""
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.start"] = ""
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.equality"] = ""
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.evaluate"] = ""
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.halfStart"] = ""
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Cluster.balance_read"] = ""
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Cluster.square_read"] = ""
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Cluster.shape_read"] = ""
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Cluster.Batch.energy_read"] = ""
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Cluster.Batch.weight_read"] = ""
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Cluster.Batch.contrast_read"] = ""
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Band.not_both"] = ""
  smaller["Matching.glue"] = "Quot.sound"
  smaller["Space.Enclosures.Detect.pin_eq"] = "Quot.sound"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Circuit.apply"] = "Quot.sound"
  smaller["Seven.Cube.separation"] = "propext"
  smaller["Crossings.normal_unique"] = "propext"
  smaller["Crossings.letter"] = "propext"
  smaller["Crossings.empty_block"] = "propext"
  smaller["Crossings.middle"] = "propext"
  smaller["Crossings.Passage.exact_record"] = "propext"
  smaller["Crossings.Passage.across"] = "propext"
  smaller["Crossings.repeat_record"] = "propext"
  smaller["Space.weightPrefix_power"] = "propext"
  smaller["Space.Arithmetic.Morphism.horner"] = "propext"
  smaller["Space.Arithmetic.Morphism.addTriple"] = "propext"
  smaller["Space.Arithmetic.Morphism.subTriple"] = "propext"
  smaller["Space.Arithmetic.Morphism.scaleTriple"] = "propext"
  smaller["Space.Arithmetic.Morphism.addBlock"] = "propext"
  smaller["Space.Arithmetic.Morphism.subBlock"] = "propext"
  smaller["Space.Arithmetic.Morphism.scaleBlock"] = "propext"
  smaller["Space.Arithmetic.Morphism.dotBlock"] = "propext"
  smaller["Space.Arithmetic.Morphism.scaleRow"] = "propext"
  smaller["Space.Arithmetic.Morphism.addRow"] = "propext"
  smaller["Space.Arithmetic.Morphism.transpose"] = "propext"
  smaller["Space.Arithmetic.map_input"] = "propext"
  smaller["Space.Arithmetic.Morphism.add4"] = "propext"
  smaller["Space.Arithmetic.Morphism.sub4"] = "propext"
  smaller["Space.Arithmetic.Morphism.scale4"] = "propext"
  smaller["Space.Arithmetic.Morphism.scale3"] = "propext"
  smaller["Space.Arithmetic.Morphism.plus3"] = "propext"
  smaller["Space.Arithmetic.Morphism.dot4"] = "propext"
  smaller["Space.Arithmetic.Morphism.dot3"] = "propext"
  smaller["Space.Arithmetic.Circuit.input_output"] = "propext"
  smaller["Space.Arithmetic.Circuit.eval_morphism"] = "propext"
  smaller["Space.Arithmetic.Circuit.tape_induct"] = "propext"
  smaller["Crossings.Erases.round_trip"] = "propext"
  smaller["Crossings.Erases.return_trip"] = "propext"
  smaller["Crossings.push_twice"] = "propext"
  smaller["Crossings.Erases.invariant"] = "propext"
  smaller["Crossings.Reduced.fixed"] = "propext"
  smaller["Probes.congruence"] = "propext"
  smaller["Crossings.Passage.erase"] = "propext"
  smaller["Crossings.Passage.list"] = "propext"
  smaller["Seven.bin_ranges"] = "propext"
  smaller["Seven.bin_order"] = "propext"
  smaller["Seven.closest_bin"] = "propext"
  smaller["Space.Arithmetic.Circuit.column_add"] = "propext"
  smaller["Space.Horizon.Shared.Driver.line_size"] = "propext"
  smaller["Space.Horizon.Shared.Driver.keep"] = "propext"
  smaller["Space.Horizon.Shared.Driver.prefix_entry"] = "propext"
  smaller["Space.Horizon.Shared.Driver.tip"] = "propext"
  smaller["Space.Horizon.Shared.Driver.start_eq"] = "propext"
  smaller["Space.Horizon.Shared.Driver.series_eq"] = "propext"
  smaller["Space.Horizon.Shared.Driver.jump_eq"] = "propext"
  smaller["Space.Horizon.Shared.previous_bound"] = "propext"
  smaller["Space.Horizon.Shared.Driver.billed_eq"] = "propext"
  smaller["Space.Horizon.Shared.Driver.counted_eq"] = "propext"
  smaller["Space.Horizon.Shared.pair_size"] = "propext"
  smaller["Space.Horizon.Shared.Driver.single_eq"] = "propext"
  smaller["Space.Horizon.Shared.uniqueCost_save"] = "propext"
  smaller["Space.Newton.cost_times"] = "propext"
  smaller["Space.Newton.cost_cut"] = "propext"
  smaller["Space.Newton.eval_add"] = "propext"
  smaller["Space.Newton.eval_cut"] = "propext"
  smaller["Space.Newton.mulIndex_shift"] = "propext"
  smaller["Space.Newton.diff_eq"] = "propext"
  smaller["Space.Newton.allPairs_ok"] = "propext"
  smaller["Space.Newton.Family.table_slopes"] = "propext"
  smaller["Space.Newton.Ribbon.denom_eq"] = "propext"
  smaller["Space.Newton.Ribbon.Sheet.lens_test"] = "propext"
  smaller["Space.Newton.Ribbon.Sheet.vector_test"] = "propext"
  smaller["Space.Newton.Ribbon.Sheet.area_test"] = "propext"
  smaller["Space.Newton.Ribbon.Sec.rowBudget_eq"] = "propext"
  smaller["Space.Newton.Radix.digit_zero"] = "propext"
  smaller["Space.Newton.Radix.digit_succ"] = "propext"
  smaller["Space.Newton.Radix.stripe_zero"] = "propext"
  smaller["Space.Newton.Radix.stripe_succ"] = "propext"
  smaller["Space.Newton.Radix.Spec.safe_of_test"] = "propext"
  smaller["Space.Newton.Radix.all3"] = "propext"
  smaller["Space.Tidal.Shooting.Reduce.equalList_ok"] = "propext"
  smaller["Space.Tidal.Shooting.Reduce.body_append"] = "propext"
  smaller["Space.Sides.map_eq_iff"] = "propext"
  smaller["Space.Sides.equal_map"] = "propext"
  smaller["Space.Sides.compare_map"] = "propext"
  smaller["Space.Tidal.LongRange.Impact.QuotientTest.all_names"] = "propext"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.size"] = "propext"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.separate"] = "propext"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.halfSize"] = "propext"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.gravity_sound"] = "propext"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.first_read"] = "propext"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.second_read"] = "propext"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Positive.domain"] = "propext"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Positive.gap"] = "propext"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Negative.domain"] = "propext"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Negative.gap"] = "propext"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Controls.fits_reversal"] = "propext"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Controls.width_positive"] = "propext"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Controls.width_negative"] = "propext"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Controls.discrepancy_positive"] = "propext"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Controls.discrepancy_negative"] = "propext"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Lift.Resolution.extra_positive"] = "propext"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Lift.Resolution.extra_negative"] = "propext"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Free.gravity_sound"] = "propext"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Free.first_read"] = "propext"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Free.adjusted_sound"] = "propext"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Free.second_read"] = "propext"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Free.Opposite.domain"] = "propext"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Free.Opposite.gap"] = "propext"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Free.Comparable.domain"] = "propext"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Free.Comparable.gap"] = "propext"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Free.Controls.fits_reversal"] = "propext"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Free.Controls.width_opposite"] = "propext"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Free.Controls.width_comparable"] = "propext"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Free.Controls.discrepancy_opposite"] = "propext"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Free.Controls.discrepancy_comparable"] = "propext"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Lift.Hidden.extra_opposite"] = "propext"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Lift.Hidden.extra_moderate"] = "propext"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Cluster.Trio.base_read"] = "propext"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Cluster.Trio.read_a"] = "propext"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Cluster.Trio.read_b"] = "propext"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Cluster.Trio.read_c"] = "propext"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Cluster.Trio.SameEnergy.domain"] = "propext"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Cluster.Trio.SameEnergy.gap"] = "propext"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Cluster.Trio.SameSpin.domain"] = "propext"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Cluster.Trio.SameSpin.gap"] = "propext"
  smaller["Space.Tidal.LongRange.Impact.Turning.Zero.scale_p"] = "propext"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Cluster.Batch.Three.domain"] = "propext"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Cluster.Batch.Five.domain"] = "propext"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Cluster.Controls.fits_reversed"] = "propext"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Cluster.Controls.center_reversed"] = "propext"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Cluster.Controls.tiny_energy"] = "propext"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Cluster.Controls.tiny_spin"] = "propext"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Cluster.Controls.tiny_three"] = "propext"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Cluster.Controls.tiny_five"] = "propext"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Cluster.Known.lead_read"] = "propext"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Cluster.Known.follow_read"] = "propext"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Cluster.Known.domain"] = "propext"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Cluster.Known.margins"] = "propext"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Cluster.Known.Controls.reverse_fits"] = "propext"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Cluster.Known.Controls.reduce_radius"] = "propext"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Cluster.Known.Controls.changed_separation"] = "propext"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Cluster.Slope.lead_read"] = "propext"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Cluster.Slope.follow_read"] = "propext"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Cluster.Slope.domain"] = "propext"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Cluster.Slope.margins"] = "propext"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Cluster.Slope.Controls.reverse_fits"] = "propext"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Cluster.Slope.Controls.reduce_radius"] = "propext"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Cluster.Slope.Controls.changed_separation"] = "propext"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Locator.lower_sign"] = "propext"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Locator.upper_sign"] = "propext"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Locator.available"] = "propext"
  smaller["Crossings.Erases.parity"] = "propext, Quot.sound"
  smaller["Crossings.Passage.same_hemisphere"] = "propext, Quot.sound"
  smaller["Matching.fixed_iff"] = "propext, Quot.sound"
  smaller["Probes.read_eq"] = "propext, Quot.sound"
  smaller["Space.Horizon.cost_le"] = "propext, Quot.sound"
  smaller["Space.Arithmetic.mapped_getD"] = "propext, Quot.sound"
  smaller["Space.Arithmetic.Morphism.zeroRow"] = "propext, Quot.sound"
  smaller["Space.Arithmetic.Morphism.atNode"] = "propext, Quot.sound"
  smaller["Space.Arithmetic.Morphism.sumRows"] = "propext, Quot.sound"
  smaller["Space.Arithmetic.Morphism.correct"] = "propext, Quot.sound"
  smaller["Space.Arithmetic.Morphism.adjust"] = "propext, Quot.sound"
  smaller["Space.Arithmetic.Morphism.forward"] = "propext, Quot.sound"
  smaller["Space.Arithmetic.Morphism.neg"] = "propext, Quot.sound"
  smaller["Space.Search.Agrees.issue_eq"] = "propext, Quot.sound"
  smaller["Space.Search.bitsOrder_bits"] = "propext, Quot.sound"
  smaller["Space.Search.bits_enough"] = "propext, Quot.sound"
  smaller["Space.Arithmetic.Circuit.map_history_get"] = "propext, Quot.sound"
  smaller["Space.Arithmetic.Circuit.map_cell"] = "propext, Quot.sound"
  smaller["Space.Arithmetic.Circuit.map_conv_prefix"] = "propext, Quot.sound"
  smaller["Space.Arithmetic.Circuit.map_convolve"] = "propext, Quot.sound"
  smaller["Space.Arithmetic.Circuit.map_constant"] = "propext, Quot.sound"
  smaller["Space.Arithmetic.Circuit.eval_read"] = "propext, Quot.sound"
  smaller["Space.Arithmetic.Circuit.enumerated"] = "propext, Quot.sound"
  smaller["Crossings.Erases.length"] = "propext, Quot.sound"
  smaller["Probes.bit"] = "propext, Quot.sound"
  smaller["Probes.split"] = "propext, Quot.sound"
  smaller["Space.Arithmetic.Circuit.triangle_two"] = "propext, Quot.sound"
  smaller["Space.Search.Prefix.fromTable_size"] = "propext, Quot.sound"
  smaller["Space.Horizon.Shared.terms_pos"] = "propext, Quot.sound"
  smaller["Space.Horizon.Shared.narrow_count"] = "propext, Quot.sound"
  smaller["Space.Horizon.Shared.narrow_side"] = "propext, Quot.sound"
  smaller["Space.Horizon.Shared.shortlist_count"] = "propext, Quot.sound"
  smaller["Space.Horizon.Shared.Cache.only_ticket"] = "propext, Quot.sound"
  smaller["Space.Horizon.Shared.shortlist_only"] = "propext, Quot.sound"
  smaller["Space.Horizon.Shared.cutBits_eq"] = "propext, Quot.sound"
  smaller["Space.Horizon.Shared.bitDepth_mod"] = "propext, Quot.sound"
  smaller["Space.Local.peak_aux"] = "propext, Quot.sound"
  smaller["Space.Local.peak"] = "propext, Quot.sound"
  smaller["Space.Newton.cost_plus"] = "propext, Quot.sound"
  smaller["Space.Newton.cost_mul"] = "propext, Quot.sound"
  smaller["Space.Newton.Surface.arranged_ok"] = "propext, Quot.sound"
  smaller["Space.Newton.Ribbon.mask_div"] = "propext, Quot.sound"
  smaller["Space.Newton.Ribbon.Layout.accepts_iff"] = "propext, Quot.sound"
  smaller["Space.Newton.Ribbon.Recover.all_pairs"] = "propext, Quot.sound"
  smaller["Space.Newton.Ribbon.Recover.ceilings"] = "propext, Quot.sound"
  smaller["Space.Newton.Ribbon.Sec.ceiling"] = "propext, Quot.sound"
  smaller["Space.Newton.Ribbon.Sec.Refine.bits_succ"] = "propext, Quot.sound"
  smaller["Space.Newton.Radix.digit_and"] = "propext, Quot.sound"
  smaller["Space.Newton.Radix.lower_bound"] = "propext, Quot.sound"
  smaller["Space.Tidal.Shooting.Reduce.join_eq"] = "propext, Quot.sound"
  smaller["Space.Tidal.Shooting.Reduce.Five.ordered"] = "propext, Quot.sound"
  smaller["Space.Tidal.Shooting.Precise.district_of"] = "propext, Quot.sound"
  smaller["Space.Tidal.LongRange.relabel_valid"] = "propext, Quot.sound"
  smaller["Space.Tidal.LongRange.Impact.QuotientTest.Example.triangle_valid"] = "propext, Quot.sound"
  smaller["Space.Tidal.LongRange.Impact.QuotientTest.Example.turn_valid"] = "propext, Quot.sound"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.Sim.sum"] = "propext, Quot.sound"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.Sim.back"] = "propext, Quot.sound"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.Sim.mix"] = "propext, Quot.sound"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.Sim.correction"] = "propext, Quot.sound"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.Sim.agree_source"] = "propext, Quot.sound"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.Sim.agree_primary"] = "propext, Quot.sound"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.Sim.agree_mixed"] = "propext, Quot.sound"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.Sim.agree_completeSides"] = "propext, Quot.sound"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.Sim.agree_step"] = "propext, Quot.sound"
  smaller["Space.Tidal.LongRange.Impact.Turning.Shape.expand"] = "propext, Quot.sound"
  smaller["Space.Tidal.LongRange.Impact.Turning.Zero.scale_q"] = "propext, Quot.sound"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Cluster.Batch.Layout.top_even"] = "propext, Quot.sound"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Cluster.Batch.Layout.below"] = "propext, Quot.sound"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Cluster.Batch.Layout.column"] = "propext, Quot.sound"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Cluster.Batch.read_input"] = "propext, Quot.sound"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Cluster.Batch.Three.valid"] = "propext, Quot.sound"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Cluster.Batch.Three.pairs0"] = "propext, Quot.sound"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Cluster.Batch.Three.pairs1"] = "propext, Quot.sound"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Cluster.Batch.Three.pairs2"] = "propext, Quot.sound"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Cluster.Batch.Five.valid"] = "propext, Quot.sound"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Cluster.Batch.Five.pairs0"] = "propext, Quot.sound"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Cluster.Batch.Five.pairs1"] = "propext, Quot.sound"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Cluster.Batch.Five.pairs2"] = "propext, Quot.sound"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Cluster.Batch.Five.pairs3"] = "propext, Quot.sound"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Cluster.Batch.Five.pairs4"] = "propext, Quot.sound"
  smaller["Space.Tidal.LongRange.Impact.ContactSeries.Lift.Sparse.count"] = "propext, Quot.sound"
}
/^#print axioms / {
  deps = ($3 in smaller) ? smaller[$3] : "propext, Classical.choice, Quot.sound"
  if (deps == "")
    printf "%cThreeBody.%s%c does not depend on any axioms\n", 39, $3, 39
  else
    printf "%cThreeBody.%s%c depends on axioms: [%s]\n", 39, $3, 39, deps
}' Audit.lean)"
if [ "$audit" != "$reports" ]; then
  echo 'Unexpected axiom report. Inspect Audit.lean and the output above.' >&2
  exit 1
fi

# The public proof index lists each audited declaration once.
names="$(awk '/^#print axioms / { print $3 }' Audit.lean | LC_ALL=C sort)"
# Check every public lemma and theorem declared in the proof modules.
# Source convention: one declaration per header and named namespace ends.
public_names="$(LC_ALL=C awk '
FNR == 1 {depth = 0; prefix[0] = ""}
$1 == "namespace" {
  if ($2 == "ThreeBody") {part[depth+1] = $2; prefix[depth+1] = ""}
  else {
    part[depth+1] = $2
    sub(/^ThreeBody\./, "", $2)
    prefix[depth+1] = prefix[depth] $2 "."
  }
  depth++
  next
}
$1 == "end" && depth > 0 && $2 == part[depth] {depth--; next}
{
  sub(/^@\[simp\][[:space:]]+/, "")
  if ($1 == "lemma" || $1 == "theorem") print prefix[depth] $2
}' ThreeBody/*.lean | LC_ALL=C sort)"
if [ "$names" != "$public_names" ]; then
  echo 'The audit must list every public lemma and theorem declared in ThreeBody/.' >&2
  exit 1
fi
for page in docs/Audit*.md; do
  if ! grep -Fq "($(basename "$page"))" docs/ProofIndex.md; then
    echo "Missing proof index link to $page." >&2
    exit 1
  fi
done
listed="$(awk -F '`' '/^\* \[`/ { print $2 }' docs/Audit*.md | LC_ALL=C sort)"
if [ "$names" != "$listed" ] || [ -n "$(printf '%s\n' "$names" | uniq -d)" ]; then
  echo 'The declaration lists linked from docs/ProofIndex.md must match Audit.lean exactly.' >&2
  exit 1
fi
printf 'All %s named axiom reports and proof index entries matched.\n' "$expected"
# One process per proof module avoids a multi-module crash seen on macOS.
# ThreeBody.lean just imports the library and declares no constants.
LEAN_NUM_THREADS=1 lake env bash -euo pipefail -c '
  for source in ThreeBody/*.lean; do
    file="${source##*/}"
    leanchecker --verbose "ThreeBody.${file%.lean}"
  done
'
printf 'Kernel replay completed. All %s axiom reports matched.\n' "$expected"
