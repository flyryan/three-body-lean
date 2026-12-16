module

public import ThreeBody.SpaceRarityFocus4

/-! # Strict localization of possible exceptions (5/6) -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc

set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

lemma focus25 : Band.Clear (Hull.apply Hull.discard) ⟨0,2199023255552⟩ ⟨2199023255552,3298534883328⟩ ⟨39582418599936,52776558133248⟩ := by
  refine Band.checked
    (.y (.x (.z (.x .leaf (.y (.z (.y .leaf .leaf) .leaf) (.y .leaf .leaf))) (.y .leaf .leaf)) (.z
      (.x (.y (.y .leaf .leaf) (.y .leaf .leaf)) .leaf) (.y .leaf .leaf))) (.x (.z (.y (.y .leaf
      .leaf) (.y .leaf .leaf)) (.y .leaf .leaf)) (.z (.y .leaf .leaf) .leaf))) ?_
  decide +kernel

lemma focus26 : Band.Clear (Hull.apply Hull.discard) ⟨2199023255552,4398046511104⟩ ⟨2199023255552,3298534883328⟩ ⟨26388279066624,52776558133248⟩ := by
  refine Band.checked
    (.z (.x (.y (.z (.x (.z .leaf (.y (.y (.x (.z (.y .leaf .leaf) .leaf) .leaf) .leaf) .leaf))
      .leaf) .leaf) .leaf) .leaf) .leaf) ?_
  decide +kernel

lemma focus27 : Band.Clear (Hull.apply Hull.discard) ⟨0,2199023255552⟩ ⟨3298534883328,4398046511104⟩ ⟨26388279066624,39582418599936⟩ := by
  refine Band.checked
    (.y (.x (.z (.z .leaf (.y (.x (.y .leaf .leaf) (.y (.x (.z .leaf .leaf) (.z (.y .leaf .leaf)
      (.y .leaf .leaf))) (.x (.z .leaf .leaf) (.x (.z (.y .leaf .leaf) .leaf) .leaf)))) (.x (.y
      .leaf .leaf) (.y (.x (.z .leaf .leaf) .leaf) (.x (.z .leaf .leaf) .leaf))))) (.y (.x (.z (.y
      .leaf .leaf) .leaf) (.z (.y (.z .leaf .leaf) (.x .leaf .leaf)) (.y .leaf .leaf))) (.x (.z
      (.y .leaf .leaf) .leaf) (.x (.z (.y .leaf .leaf) (.y .leaf .leaf)) .leaf)))) (.z (.y (.x (.z
      .leaf .leaf) .leaf) .leaf) .leaf)) (.x (.z (.y (.x (.z (.y .leaf .leaf) (.y .leaf .leaf))
      (.x (.z (.x (.y (.z .leaf .leaf) (.z .leaf .leaf)) .leaf) (.y (.z .leaf .leaf) .leaf))
      .leaf)) (.x (.z (.y .leaf .leaf) (.y .leaf .leaf)) (.z .leaf .leaf))) (.y (.x (.z .leaf
      .leaf) (.z .leaf .leaf)) (.x (.z .leaf .leaf) .leaf))) (.z .leaf .leaf))) ?_
  decide +kernel

lemma focus28 : Band.Clear (Hull.apply Hull.discard) ⟨0,2199023255552⟩ ⟨3298534883328,4398046511104⟩ ⟨39582418599936,52776558133248⟩ := by
  refine Band.checked
    (.x (.y (.z (.y (.x .leaf (.y .leaf .leaf)) (.x .leaf .leaf)) (.y .leaf .leaf)) (.x (.z (.y
      .leaf (.z .leaf .leaf)) (.y .leaf .leaf)) .leaf)) .leaf) ?_
  decide +kernel

lemma focus29 : Band.Clear (Hull.apply Hull.discard) ⟨2199023255552,4398046511104⟩ ⟨3298534883328,4398046511104⟩ ⟨26388279066624,52776558133248⟩ := by
  refine Band.checked
    (.z (.y (.x .leaf .leaf) (.x (.z .leaf .leaf) .leaf)) .leaf) ?_
  decide +kernel

lemma focus30 : Band.Clear (Hull.apply Hull.discard) ⟨4398046511104,8796093022208⟩ ⟨2199023255552,4398046511104⟩ ⟨0,52776558133248⟩ := by
  refine Band.checked
    (.y (.z .leaf (.x (.z (.y (.x .leaf .leaf) .leaf) .leaf) .leaf)) .leaf) ?_
  decide +kernel

lemma focus31 : Band.Clear (Hull.apply Hull.discard) ⟨0,8796093022208⟩ ⟨0,4398046511104⟩ ⟨52776558133248,105553116266496⟩ := by
  refine Band.checked
    (.y (.x (.z (.y (.x (.z (.y (.x .leaf (.z (.y .leaf .leaf) .leaf)) (.x (.z (.y .leaf (.x .leaf
      (.z .leaf .leaf))) (.y .leaf .leaf)) (.y .leaf .leaf))) (.y .leaf .leaf)) (.z (.y (.x (.z
      (.y .leaf .leaf) (.y .leaf .leaf)) .leaf) (.x (.z .leaf .leaf) .leaf)) (.y (.y (.x (.x .leaf
      (.z (.z .leaf .leaf) (.z .leaf .leaf))) (.z .leaf (.x (.y (.z .leaf (.x .leaf .leaf)) .leaf)
      .leaf))) .leaf) .leaf))) (.x (.z (.y (.z (.y (.x (.x .leaf .leaf) .leaf) .leaf) .leaf) (.y
      .leaf .leaf)) (.y .leaf .leaf)) .leaf)) (.z (.y (.x .leaf (.y (.z (.y (.y (.x .leaf (.x (.y
      (.y (.z (.x .leaf .leaf) .leaf) .leaf) .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf)) (.x .leaf
      .leaf)) .leaf)) (.y (.y (.z .leaf (.z .leaf .leaf)) .leaf) .leaf)) (.x (.x (.z (.x (.y (.z
      (.y (.z .leaf .leaf) (.z .leaf .leaf)) (.y .leaf .leaf)) (.x (.z (.y (.z .leaf .leaf) (.z
      .leaf .leaf)) (.y .leaf .leaf)) .leaf)) .leaf) (.z (.x (.y .leaf .leaf) .leaf) .leaf))
      .leaf) .leaf)) ?_
  decide +kernel

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
