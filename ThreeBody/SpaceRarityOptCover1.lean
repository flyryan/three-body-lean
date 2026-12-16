module

public import ThreeBody.SpaceRarityOptPatch

/-! # Excluding regions away from the maximizing split (1/2) -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc

set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

lemma celllocalization1 : Band.Clear hotTest ⟨0,1099511627776⟩ ⟨0,1172812402961⟩ ⟨0,52776558133248⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma celllocalization2 : Band.Clear hotTest ⟨0,549755813888⟩ ⟨0,586406201480⟩ ⟨52776558133248,79164837199872⟩ := by
  refine Band.checked
    (.z .leaf (.z .leaf (.y (.x .leaf (.y .leaf (.x .leaf .leaf))) (.x (.y .leaf (.x .leaf .leaf))
      .leaf)))) ?_
  decide +kernel

lemma celllocalization3 : Band.Clear hotTest ⟨0,274877906944⟩ ⟨0,146601550370⟩ ⟨79164837199872,85761906966528⟩ := by
  refine Band.checked
    (.x .leaf (.y .leaf (.x .leaf (.z .leaf (.y .leaf (.x .leaf (.z .leaf (.z .leaf .leaf))))))))
      ?_
  decide +kernel

lemma celllocalization4 : Band.Clear hotTest ⟨0,137438953472⟩ ⟨146601550370,293203100740⟩ ⟨79164837199872,85761906966528⟩ := by
  refine Band.checked
    (.y .leaf (.x .leaf (.z .leaf (.y .leaf (.x .leaf (.z .leaf (.z .leaf .leaf))))))) ?_
  decide +kernel

lemma celllocalization5 : Band.Clear hotTest ⟨137438953472,274877906944⟩ ⟨146601550370,219902325555⟩ ⟨79164837199872,85761906966528⟩ := by
  refine Band.checked
    (.z .leaf (.x (.z .leaf (.z .leaf .leaf)) (.y (.z .leaf (.z (.z .leaf .leaf) .leaf)) (.x (.z
      .leaf (.z (.z (.y .leaf .leaf) .leaf) .leaf)) (.z (.y .leaf (.z .leaf .leaf)) (.z (.z .leaf
      .leaf) .leaf)))))) ?_
  decide +kernel

lemma celllocalization6 : Band.Clear hotTest ⟨137438953472,206158430208⟩ ⟨219902325555,293203100740⟩ ⟨79164837199872,85761906966528⟩ := by
  refine Band.checked
    (.z .leaf (.y (.z .leaf (.z (.x .leaf (.z .leaf (.y .leaf .leaf))) .leaf)) (.x (.z .leaf (.z
      (.x .leaf (.z .leaf (.z .leaf .leaf))) .leaf)) (.z (.z .leaf .leaf) (.z (.z .leaf (.z .leaf
      .leaf)) .leaf))))) ?_
  decide +kernel

lemma celllocalization7 : Band.Clear hotTest ⟨206158430208,274877906944⟩ ⟨219902325555,293203100740⟩ ⟨79164837199872,85761906966528⟩ := by
  refine Band.checked
    (.z (.y .leaf (.x .leaf .leaf)) (.y (.x (.z (.z .leaf .leaf) (.z (.z .leaf .leaf) .leaf)) (.z
      (.z (.y .leaf .leaf) .leaf) (.y (.x (.z (.z .leaf .leaf) .leaf) .leaf) .leaf))) (.x (.z (.z
      (.y .leaf .leaf) .leaf) (.y (.x (.z (.z .leaf .leaf) .leaf) .leaf) .leaf)) .leaf))) ?_
  decide +kernel

lemma celllocalization8 : Band.Clear hotTest ⟨274877906944,549755813888⟩ ⟨0,146601550370⟩ ⟨79164837199872,85761906966528⟩ := by
  refine Band.checked
    (.x (.y .leaf (.z .leaf (.x (.z .leaf (.z (.z .leaf .leaf) .leaf)) (.y (.z .leaf (.z (.z .leaf
      .leaf) .leaf)) (.x (.z .leaf (.z (.z .leaf .leaf) .leaf)) .leaf))))) (.y (.x .leaf .leaf)
      .leaf)) ?_
  decide +kernel

lemma celllocalization9 : Band.Clear hotTest ⟨274877906944,343597383680⟩ ⟨146601550370,219902325555⟩ ⟨79164837199872,82463372083200⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma celllocalization10 : Band.Clear hotTest ⟨274877906944,343597383680⟩ ⟨146601550370,183251937962⟩ ⟨82463372083200,85761906966528⟩ := by
  refine Band.checked
    (.x (.z (.y .leaf (.x .leaf (.z .leaf (.y .leaf (.x .leaf (.y .leaf .leaf)))))) (.z (.z .leaf
      .leaf) .leaf)) (.z (.z .leaf (.y (.x .leaf (.y .leaf .leaf)) (.x (.y (.x .leaf .leaf) .leaf)
      .leaf))) (.z (.z .leaf .leaf) .leaf))) ?_
  decide +kernel

lemma celllocalization11 : Band.Clear hotTest ⟨274877906944,343597383680⟩ ⟨183251937962,219902325555⟩ ⟨82463372083200,85761906966528⟩ := by
  refine Band.checked
    (.x (.z (.y (.z .leaf (.x (.z .leaf (.y (.x .leaf (.y .leaf (.x .leaf (.z .leaf .leaf)))) (.x
      (.y .leaf (.z .leaf (.z .leaf .leaf))) (.y (.x (.y .leaf .leaf) .leaf) .leaf)))) (.y (.x (.z
      .leaf (.y (.x .leaf .leaf) .leaf)) .leaf) .leaf))) (.z .leaf .leaf)) (.z (.z .leaf .leaf)
      .leaf)) .leaf) ?_
  decide +kernel

lemma celllocalization12 : Band.Clear hotTest ⟨343597383680,412316860416⟩ ⟨146601550370,219902325555⟩ ⟨79164837199872,85761906966528⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma celllocalization13 : Band.Clear hotTest ⟨274877906944,412316860416⟩ ⟨219902325555,293203100740⟩ ⟨79164837199872,85761906966528⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma celllocalization14 : Band.Clear hotTest ⟨412316860416,549755813888⟩ ⟨146601550370,293203100740⟩ ⟨79164837199872,85761906966528⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma celllocalization15 : Band.Clear hotTest ⟨0,137438953472⟩ ⟨293203100740,439804651110⟩ ⟨79164837199872,85761906966528⟩ := by
  refine Band.checked
    (.x .leaf (.z .leaf (.y (.z .leaf (.z (.y .leaf (.x .leaf (.x .leaf (.y (.x .leaf (.z .leaf
      (.z .leaf .leaf))) (.z .leaf (.z .leaf .leaf)))))) .leaf)) (.y (.x (.z .leaf (.z .leaf
      .leaf)) (.z (.y .leaf .leaf) (.z (.y (.x (.y .leaf (.x .leaf (.x .leaf .leaf))) (.y (.x (.z
      .leaf (.y .leaf .leaf)) .leaf) .leaf)) (.x (.x .leaf .leaf) .leaf)) .leaf))) (.x (.z .leaf
      (.z (.y .leaf (.x .leaf .leaf)) .leaf)) .leaf))))) ?_
  decide +kernel

lemma celllocalization16 : Band.Clear hotTest ⟨137438953472,206158430208⟩ ⟨293203100740,366503875925⟩ ⟨79164837199872,82463372083200⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma celllocalization17 : Band.Clear hotTest ⟨137438953472,171798691840⟩ ⟨293203100740,329853488332⟩ ⟨82463372083200,84112639524864⟩ := by
  refine Band.checked
    (.y .leaf (.x .leaf (.z .leaf (.y .leaf (.x .leaf .leaf))))) ?_
  decide +kernel

lemma celllocalization18 : Band.Clear hotTest ⟨137438953472,171798691840⟩ ⟨293203100740,311528294536⟩ ⟨84112639524864,84937273245696⟩ := by
  refine Band.checked
    (.x (.x .leaf (.z .leaf (.z .leaf .leaf))) (.y (.z .leaf (.z .leaf .leaf)) (.x (.z (.z .leaf
      .leaf) (.z .leaf .leaf)) (.z (.y .leaf (.z (.z .leaf .leaf) .leaf)) (.z .leaf .leaf))))) ?_
  decide +kernel

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
