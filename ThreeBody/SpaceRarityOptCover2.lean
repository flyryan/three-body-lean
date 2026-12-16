module

public import ThreeBody.SpaceRarityOptCover1

/-! # Excluding regions away from the maximizing split (2/2) -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc

set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

lemma celllocalization19 : Band.Clear hotTest ⟨137438953472,171798691840⟩ ⟨311528294536,329853488332⟩ ⟨84112639524864,84937273245696⟩ := by
  refine Band.checked
    (.x (.y (.z .leaf (.z .leaf .leaf)) (.x (.z .leaf (.z .leaf .leaf)) (.z (.z .leaf .leaf) (.z
      .leaf .leaf)))) (.y (.x (.z (.z .leaf .leaf) (.z .leaf .leaf)) (.z (.z (.z (.z .leaf .leaf)
      .leaf) .leaf) (.z .leaf .leaf))) (.x (.z (.z (.z .leaf .leaf) .leaf) (.z .leaf .leaf)) (.z
      (.y (.x (.z (.z .leaf .leaf) .leaf) .leaf) .leaf) .leaf)))) ?_
  decide +kernel

lemma celllocalization20 : Band.Clear hotTest ⟨137438953472,171798691840⟩ ⟨293203100740,329853488332⟩ ⟨84937273245696,85761906966528⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma celllocalization21 : Band.Clear hotTest ⟨171798691840,206158430208⟩ ⟨293203100740,329853488332⟩ ⟨82463372083200,85761906966528⟩ := by
  refine Band.checked
    (.z (.y (.z .leaf (.y .leaf (.x (.x (.z .leaf (.y .leaf (.x .leaf .leaf))) .leaf) .leaf)))
      .leaf) (.z (.y (.x (.y (.z .leaf (.y .leaf .leaf)) (.z (.y .leaf (.x (.z (.y .leaf (.x (.z
      (.z .leaf .leaf) .leaf) .leaf)) .leaf) .leaf)) .leaf)) (.y (.z .leaf .leaf) .leaf)) (.x (.y
      (.x (.z (.y (.x (.z (.y (.x (.z .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)
      .leaf) .leaf) .leaf)) .leaf)) ?_
  decide +kernel

lemma celllocalization22 : Band.Clear hotTest ⟨137438953472,206158430208⟩ ⟨329853488332,366503875925⟩ ⟨82463372083200,85761906966528⟩ := by
  refine Band.checked
    (.x (.z (.y (.x .leaf .leaf) .leaf) (.z (.y (.x (.y (.x (.z .leaf (.z .leaf .leaf)) (.z (.z
      .leaf .leaf) (.z .leaf .leaf))) (.x (.z (.z .leaf .leaf) (.z .leaf .leaf)) (.y (.x (.z (.z
      .leaf .leaf) (.z .leaf .leaf)) .leaf) .leaf))) (.y (.x (.z (.y (.x (.z .leaf .leaf) .leaf)
      .leaf) .leaf) .leaf) .leaf)) (.x (.y (.x (.y (.x (.z .leaf (.z .leaf .leaf)) .leaf) .leaf)
      .leaf) .leaf) .leaf)) .leaf)) .leaf) ?_
  decide +kernel

lemma celllocalization23 : Band.Clear hotTest ⟨206158430208,274877906944⟩ ⟨293203100740,366503875925⟩ ⟨79164837199872,85761906966528⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma celllocalization24 : Band.Clear hotTest ⟨137438953472,274877906944⟩ ⟨366503875925,439804651110⟩ ⟨79164837199872,85761906966528⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma celllocalization25 : Band.Clear hotTest ⟨0,274877906944⟩ ⟨439804651110,586406201480⟩ ⟨79164837199872,85761906966528⟩ := by
  refine Band.checked
    (.x (.y (.x (.z .leaf .leaf) .leaf) .leaf) .leaf) ?_
  decide +kernel

lemma celllocalization26 : Band.Clear hotTest ⟨274877906944,549755813888⟩ ⟨293203100740,586406201480⟩ ⟨79164837199872,85761906966528⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma celllocalization27 : Band.Clear hotTest ⟨0,549755813888⟩ ⟨0,586406201480⟩ ⟨85761906966528,92358976733184⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma celllocalization28 : Band.Clear hotTest ⟨0,549755813888⟩ ⟨0,586406201480⟩ ⟨92358976733184,105553116266496⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma celllocalization29 : Band.Clear hotTest ⟨549755813888,1099511627776⟩ ⟨0,586406201480⟩ ⟨52776558133248,105553116266496⟩ := by
  refine Band.checked
    (.y .leaf .leaf) ?_
  decide +kernel

lemma celllocalization30 : Band.Clear hotTest ⟨0,1099511627776⟩ ⟨586406201480,1172812402961⟩ ⟨52776558133248,105553116266496⟩ := by
  refine Band.checked
    (.x (.z .leaf (.z .leaf .leaf)) .leaf) ?_
  decide +kernel

lemma celllocalization31 : Band.Clear hotTest ⟨1099511627776,2199023255552⟩ ⟨0,1172812402961⟩ ⟨0,105553116266496⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma celllocalization32 : Band.Clear hotTest ⟨0,2199023255552⟩ ⟨1172812402961,2345624805922⟩ ⟨0,105553116266496⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma celllocalization33 : Band.Clear hotTest ⟨2199023255552,4398046511104⟩ ⟨0,2345624805922⟩ ⟨0,105553116266496⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma celllocalization34 : Band.Clear hotTest ⟨0,4398046511104⟩ ⟨2345624805922,4691249611844⟩ ⟨0,105553116266496⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma celllocalization35 : Band.Clear hotTest ⟨4398046511104,8796093022208⟩ ⟨0,4691249611844⟩ ⟨0,105553116266496⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma celllocalization36 : Band.Clear hotTest ⟨0,8796093022208⟩ ⟨4691249611844,9382499223689⟩ ⟨0,105553116266496⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

theorem cert_localization : Band.Clear hotTest broad tickBox angular := by
  refine Band.joinY ?_ ?_
  refine Band.joinX ?_ ?_
  refine Band.joinY ?_ ?_
  refine Band.joinX ?_ ?_
  refine Band.joinY ?_ ?_
  refine Band.joinX ?_ ?_
  refine Band.joinZ ?_ ?_
  exact celllocalization1
  refine Band.joinY ?_ ?_
  refine Band.joinX ?_ ?_
  refine Band.joinZ ?_ ?_
  exact celllocalization2
  refine Band.joinZ ?_ ?_
  refine Band.joinZ ?_ ?_
  refine Band.joinY ?_ ?_
  refine Band.joinX ?_ ?_
  refine Band.joinY ?_ ?_
  exact celllocalization3
  refine Band.joinX ?_ ?_
  exact celllocalization4
  refine Band.joinY ?_ ?_
  exact celllocalization5
  refine Band.joinX ?_ ?_
  exact celllocalization6
  exact celllocalization7
  refine Band.joinY ?_ ?_
  exact celllocalization8
  refine Band.joinX ?_ ?_
  refine Band.joinY ?_ ?_
  refine Band.joinX ?_ ?_
  refine Band.joinZ ?_ ?_
  exact celllocalization9
  refine Band.joinY ?_ ?_
  exact celllocalization10
  exact celllocalization11
  exact celllocalization12
  exact celllocalization13
  exact celllocalization14
  refine Band.joinX ?_ ?_
  refine Band.joinY ?_ ?_
  refine Band.joinX ?_ ?_
  exact celllocalization15
  refine Band.joinY ?_ ?_
  refine Band.joinX ?_ ?_
  refine Band.joinZ ?_ ?_
  exact celllocalization16
  refine Band.joinY ?_ ?_
  refine Band.joinX ?_ ?_
  refine Band.joinZ ?_ ?_
  exact celllocalization17
  refine Band.joinZ ?_ ?_
  refine Band.joinY ?_ ?_
  exact celllocalization18
  exact celllocalization19
  exact celllocalization20
  exact celllocalization21
  exact celllocalization22
  exact celllocalization23
  exact celllocalization24
  exact celllocalization25
  exact celllocalization26
  exact celllocalization27
  exact celllocalization28
  exact celllocalization29
  exact celllocalization30
  exact celllocalization31
  exact celllocalization32
  exact celllocalization33
  exact celllocalization34
  exact celllocalization35
  exact celllocalization36

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
