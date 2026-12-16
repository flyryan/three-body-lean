module

public import ThreeBody.SpaceRarityFocus3

/-! # Strict localization of possible exceptions (4/6) -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc

set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

lemma focus18 : Band.Clear (Hull.apply Hull.discard) ⟨0,1099511627776⟩ ⟨3848290697216,4398046511104⟩ ⟨19791209299968,26388279066624⟩ := by
  refine Band.checked
    (.y (.x (.z (.y (.x .leaf (.z (.y .leaf .leaf) .leaf)) (.z .leaf .leaf)) (.y (.z .leaf .leaf)
      (.z .leaf .leaf))) (.z (.y (.y .leaf (.x (.y .leaf (.z (.x .leaf .leaf) .leaf)) .leaf)) (.x
      (.x (.z (.y .leaf .leaf) (.y .leaf .leaf)) .leaf) .leaf)) (.x (.y (.y .leaf (.z (.x .leaf
      .leaf) .leaf)) (.z (.y (.x .leaf .leaf) .leaf) .leaf)) .leaf))) (.x (.z (.y (.z .leaf .leaf)
      (.z .leaf .leaf)) (.x .leaf (.y (.z .leaf .leaf) (.z .leaf .leaf)))) (.z (.x .leaf .leaf)
      .leaf))) ?_
  decide +kernel

lemma focus19 : Band.Clear (Hull.apply Hull.discard) ⟨1099511627776,2199023255552⟩ ⟨3848290697216,4398046511104⟩ ⟨13194139533312,26388279066624⟩ := by
  refine Band.checked
    (.z (.y (.x (.z (.y (.x (.z (.y .leaf .leaf) .leaf) .leaf) .leaf) (.y (.x .leaf .leaf) (.x (.y
      .leaf .leaf) .leaf))) .leaf) .leaf) (.y (.x .leaf (.z .leaf .leaf)) (.x (.z (.y (.x .leaf
      .leaf) .leaf) .leaf) .leaf))) ?_
  decide +kernel

lemma focus20 : Band.Clear (Hull.apply Hull.discard) ⟨2199023255552,4398046511104⟩ ⟨3848290697216,4398046511104⟩ ⟨0,26388279066624⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma focus21 : Band.Clear (Hull.apply Hull.discard) ⟨0,1099511627776⟩ ⟨2199023255552,2748779069440⟩ ⟨26388279066624,39582418599936⟩ := by
  refine Band.checked
    (.z .leaf (.x .leaf (.x .leaf (.y (.z .leaf .leaf) (.z (.y .leaf (.z .leaf .leaf)) (.y .leaf
      .leaf)))))) ?_
  decide +kernel

lemma focus22 : Band.Clear (Hull.apply Hull.discard) ⟨1099511627776,2199023255552⟩ ⟨2199023255552,2748779069440⟩ ⟨26388279066624,39582418599936⟩ := by
  refine Band.checked
    (.z (.z .leaf (.y (.x (.y .leaf (.x .leaf (.z .leaf (.y .leaf .leaf)))) (.y (.x (.z (.y .leaf
      (.z .leaf .leaf)) (.y .leaf .leaf)) (.z (.z .leaf (.y .leaf .leaf)) (.y .leaf .leaf))) (.x
      (.z (.z .leaf (.y .leaf .leaf)) (.y .leaf .leaf)) (.z (.z .leaf (.y .leaf .leaf)) (.y .leaf
      .leaf))))) (.x (.y (.x .leaf (.z (.x .leaf (.z .leaf (.y .leaf .leaf))) (.y .leaf .leaf)))
      (.x (.z .leaf (.y .leaf .leaf)) (.z (.z .leaf (.y .leaf .leaf)) (.y .leaf .leaf)))) (.y (.x
      (.z (.z .leaf (.y .leaf .leaf)) (.y .leaf .leaf)) (.z (.z .leaf .leaf) .leaf)) (.x (.z (.x
      (.z .leaf (.y .leaf .leaf)) .leaf) (.y .leaf .leaf)) .leaf))))) (.y (.x (.z (.y (.x .leaf
      (.z (.y .leaf .leaf) .leaf)) (.z (.y .leaf .leaf) .leaf)) (.y (.z .leaf .leaf) .leaf)) (.z
      (.y (.y .leaf .leaf) (.y .leaf .leaf)) (.y .leaf .leaf))) (.x (.z (.y (.y .leaf .leaf) (.z
      (.y .leaf .leaf) .leaf)) (.y .leaf .leaf)) (.z (.y (.y .leaf .leaf) .leaf) .leaf)))) ?_
  decide +kernel

lemma focus23 : Band.Clear (Hull.apply Hull.discard) ⟨0,1099511627776⟩ ⟨2748779069440,3298534883328⟩ ⟨26388279066624,39582418599936⟩ := by
  refine Band.checked
    (.z (.x .leaf (.z .leaf (.y (.y .leaf (.x .leaf (.z .leaf (.y .leaf .leaf)))) (.y (.x .leaf
      (.z (.y .leaf .leaf) (.y .leaf .leaf))) (.x (.z .leaf .leaf) (.z (.y .leaf .leaf) (.y .leaf
      .leaf))))))) (.y (.x .leaf (.z (.x .leaf (.y (.z .leaf .leaf) (.z .leaf .leaf))) (.y .leaf
      .leaf))) (.x (.z .leaf .leaf) (.z (.y (.z .leaf .leaf) (.z .leaf .leaf)) (.y .leaf
      .leaf))))) ?_
  decide +kernel

lemma focus24 : Band.Clear (Hull.apply Hull.discard) ⟨1099511627776,2199023255552⟩ ⟨2748779069440,3298534883328⟩ ⟨26388279066624,39582418599936⟩ := by
  refine Band.checked
    (.z (.z .leaf (.y (.x (.y (.x (.z (.x .leaf (.z .leaf (.y .leaf .leaf))) (.y .leaf .leaf)) (.z
      (.z .leaf (.y .leaf .leaf)) (.y .leaf (.x .leaf .leaf)))) (.x (.z (.z .leaf (.y .leaf
      .leaf)) (.y .leaf .leaf)) (.z (.x (.z .leaf (.y .leaf .leaf)) .leaf) .leaf))) (.z .leaf
      .leaf)) (.x (.x (.y (.z (.z .leaf (.y .leaf .leaf)) (.y .leaf .leaf)) (.z (.y (.z .leaf
      .leaf) .leaf) .leaf)) .leaf) .leaf))) (.x (.y (.z (.y (.z (.y .leaf .leaf) .leaf) (.x (.y
      .leaf .leaf) .leaf)) (.y .leaf (.x .leaf .leaf))) (.z (.y (.x (.z (.y .leaf .leaf) .leaf)
      .leaf) .leaf) .leaf)) .leaf)) ?_
  decide +kernel

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
