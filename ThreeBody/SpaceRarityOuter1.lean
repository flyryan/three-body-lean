module

public import ThreeBody.SpaceRaritySpeedTest

/-! # Sign certificates for the velocity constraints (1/1) -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc

set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

lemma celldescending1 : Band.Clear paceTest ⟨0,8796093022208⟩ ⟨0,9382499223689⟩ ⟨0,52776558133248⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma celldescending2 : Band.Clear paceTest ⟨0,4398046511104⟩ ⟨0,4691249611844⟩ ⟨52776558133248,79164837199872⟩ := by
  refine Band.checked
    (.z .leaf (.y (.x (.y (.x .leaf .leaf) (.x .leaf .leaf)) (.y (.y (.x .leaf .leaf) .leaf)
      .leaf)) (.x (.x (.x .leaf .leaf) .leaf) .leaf))) ?_
  decide +kernel

lemma celldescending3 : Band.Clear paceTest ⟨0,2199023255552⟩ ⟨0,2345624805922⟩ ⟨79164837199872,92358976733184⟩ := by
  refine Band.checked
    (.y (.x (.z .leaf (.z .leaf (.y (.x .leaf (.y (.z .leaf (.z .leaf .leaf)) .leaf)) (.x .leaf
      .leaf)))) (.z .leaf (.y (.y (.y (.z .leaf (.x (.z .leaf (.z (.x .leaf .leaf) .leaf)) (.y (.z
      .leaf (.z (.x (.x .leaf .leaf) (.x .leaf (.x .leaf .leaf))) .leaf)) .leaf))) .leaf) .leaf)
      .leaf))) (.x (.z .leaf (.x (.x .leaf .leaf) .leaf)) .leaf)) ?_
  decide +kernel

lemma celldescending4 : Band.Clear paceTest ⟨2199023255552,3298534883328⟩ ⟨0,293203100740⟩ ⟨79164837199872,92358976733184⟩ := by
  refine Band.checked
    (.z .leaf (.y (.x (.z .leaf (.y (.x (.z .leaf (.z (.z .leaf (.x .leaf .leaf)) .leaf)) (.z
      .leaf (.z (.z .leaf (.x .leaf (.x .leaf .leaf))) .leaf))) .leaf)) (.z .leaf (.y (.x (.z
      .leaf (.z (.z .leaf (.y (.x .leaf .leaf) .leaf)) .leaf)) (.z .leaf (.z (.z .leaf (.x .leaf
      .leaf)) .leaf))) .leaf))) .leaf)) ?_
  decide +kernel

lemma celldescending5 : Band.Clear paceTest ⟨3298534883328,4398046511104⟩ ⟨0,293203100740⟩ ⟨79164837199872,92358976733184⟩ := by
  refine Band.checked
    (.z .leaf (.y (.z .leaf (.x (.y (.x (.z .leaf (.z (.z .leaf (.x .leaf .leaf)) .leaf)) (.z
      .leaf (.z (.x (.x .leaf .leaf) .leaf) .leaf))) .leaf) (.z .leaf (.z (.x (.x .leaf .leaf)
      .leaf) .leaf)))) .leaf)) ?_
  decide +kernel

lemma celldescending6 : Band.Clear paceTest ⟨2199023255552,4398046511104⟩ ⟨293203100740,586406201480⟩ ⟨79164837199872,92358976733184⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma celldescending7 : Band.Clear paceTest ⟨2199023255552,4398046511104⟩ ⟨586406201480,1172812402961⟩ ⟨79164837199872,92358976733184⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma celldescending8 : Band.Clear paceTest ⟨2199023255552,4398046511104⟩ ⟨1172812402961,2345624805922⟩ ⟨79164837199872,92358976733184⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma celldescending9 : Band.Clear paceTest ⟨0,4398046511104⟩ ⟨2345624805922,4691249611844⟩ ⟨79164837199872,92358976733184⟩ := by
  refine Band.checked
    (.x (.x (.x (.z .leaf (.z .leaf (.x .leaf .leaf))) .leaf) .leaf) .leaf) ?_
  decide +kernel

lemma celldescending10 : Band.Clear paceTest ⟨0,4398046511104⟩ ⟨0,4691249611844⟩ ⟨92358976733184,105553116266496⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma celldescending11 : Band.Clear paceTest ⟨4398046511104,8796093022208⟩ ⟨0,4691249611844⟩ ⟨52776558133248,105553116266496⟩ := by
  refine Band.checked
    (.y (.y (.y (.z (.z .leaf (.x (.x .leaf .leaf) .leaf)) (.z (.x (.y (.z .leaf (.x (.z .leaf (.y
      (.x (.z .leaf (.z (.x .leaf .leaf) .leaf)) (.z .leaf (.z .leaf .leaf))) .leaf)) (.z .leaf
      (.x (.z .leaf (.z .leaf .leaf)) .leaf)))) .leaf) (.z .leaf (.x (.x .leaf .leaf) .leaf)))
      .leaf)) .leaf) .leaf) .leaf) ?_
  decide +kernel

lemma celldescending12 : Band.Clear paceTest ⟨0,1099511627776⟩ ⟨4691249611844,9382499223689⟩ ⟨52776558133248,79164837199872⟩ := by
  refine Band.checked
    (.z .leaf (.x (.y (.x (.y .leaf (.x (.y .leaf (.z (.z .leaf (.y .leaf .leaf)) .leaf)) .leaf))
      .leaf) (.y (.z .leaf (.y (.z .leaf (.y (.x (.x .leaf .leaf) .leaf) .leaf)) .leaf)) .leaf))
      .leaf)) ?_
  decide +kernel

lemma celldescending13 : Band.Clear paceTest ⟨0,1099511627776⟩ ⟨4691249611844,9382499223689⟩ ⟨79164837199872,105553116266496⟩ := by
  refine Band.checked
    (.z (.x (.y (.x (.y (.z .leaf .leaf) (.z .leaf (.z .leaf .leaf))) .leaf) (.x (.y (.x (.z (.y
      (.z .leaf .leaf) (.z .leaf (.y .leaf .leaf))) (.y .leaf (.z .leaf .leaf))) .leaf) (.z .leaf
      (.y (.z .leaf (.y (.x (.z .leaf .leaf) .leaf) .leaf)) .leaf))) .leaf)) .leaf) .leaf) ?_
  decide +kernel

lemma celldescending14 : Band.Clear paceTest ⟨1099511627776,2199023255552⟩ ⟨4691249611844,9382499223689⟩ ⟨52776558133248,105553116266496⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma celldescending15 : Band.Clear paceTest ⟨2199023255552,4398046511104⟩ ⟨4691249611844,9382499223689⟩ ⟨52776558133248,105553116266496⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma celldescending16 : Band.Clear paceTest ⟨4398046511104,8796093022208⟩ ⟨4691249611844,9382499223689⟩ ⟨52776558133248,105553116266496⟩ := by
  refine Band.checked
    (.z .leaf .leaf) ?_
  decide +kernel

theorem cert_descending : Band.Clear paceTest broad tickBox angular := by
  refine Band.joinZ ?_ ?_
  exact celldescending1
  refine Band.joinY ?_ ?_
  refine Band.joinX ?_ ?_
  refine Band.joinZ ?_ ?_
  exact celldescending2
  refine Band.joinZ ?_ ?_
  refine Band.joinY ?_ ?_
  refine Band.joinX ?_ ?_
  exact celldescending3
  refine Band.joinY ?_ ?_
  refine Band.joinY ?_ ?_
  refine Band.joinY ?_ ?_
  refine Band.joinX ?_ ?_
  exact celldescending4
  exact celldescending5
  exact celldescending6
  exact celldescending7
  exact celldescending8
  exact celldescending9
  exact celldescending10
  exact celldescending11
  refine Band.joinX ?_ ?_
  refine Band.joinX ?_ ?_
  refine Band.joinX ?_ ?_
  refine Band.joinZ ?_ ?_
  exact celldescending12
  exact celldescending13
  exact celldescending14
  exact celldescending15
  exact celldescending16

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
