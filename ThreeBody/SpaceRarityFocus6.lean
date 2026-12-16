module

public import ThreeBody.SpaceRarityFocus5

/-! # Strict localization of possible exceptions (6/6) -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc

set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

lemma focus32 : Band.Clear (Hull.apply Hull.discard) ⟨0,4398046511104⟩ ⟨4398046511104,6597069766656⟩ ⟨0,26388279066624⟩ := by
  refine Band.checked
    (.y (.x (.z (.y (.x (.z .leaf (.y (.x (.y (.x (.z .leaf .leaf) .leaf) .leaf) .leaf) .leaf))
      .leaf) .leaf) (.x (.y (.z (.y (.x (.z (.y (.x .leaf (.z .leaf (.y .leaf .leaf))) (.x .leaf
      .leaf)) (.y (.x .leaf (.z (.y .leaf .leaf) .leaf)) (.x .leaf (.z .leaf .leaf)))) (.x .leaf
      .leaf)) (.x (.z .leaf (.y (.x .leaf .leaf) .leaf)) .leaf)) (.y (.x (.z (.y (.x .leaf .leaf)
      (.z .leaf .leaf)) (.x .leaf .leaf)) (.z (.y (.x (.z .leaf .leaf) .leaf) .leaf) (.x .leaf
      .leaf))) (.x (.z (.x .leaf .leaf) (.x .leaf (.y (.z .leaf .leaf) .leaf))) .leaf))) (.z .leaf
      (.y (.x (.z .leaf .leaf) .leaf) .leaf))) .leaf)) .leaf) .leaf) ?_
  decide +kernel

lemma focus33 : Band.Clear (Hull.apply Hull.discard) ⟨0,4398046511104⟩ ⟨4398046511104,6597069766656⟩ ⟨26388279066624,52776558133248⟩ := by
  refine Band.checked
    (.y (.x (.z (.y (.x (.z (.y (.x (.z (.y .leaf .leaf) (.y .leaf .leaf)) .leaf) (.x (.x (.z
      .leaf .leaf) .leaf) (.x .leaf .leaf))) (.x (.y (.z .leaf .leaf) (.x .leaf .leaf)) .leaf))
      (.z (.y (.x .leaf .leaf) .leaf) .leaf)) (.x (.z (.x (.y (.z (.y .leaf .leaf) (.y .leaf
      .leaf)) .leaf) .leaf) (.x (.x (.x (.y .leaf .leaf) .leaf) .leaf) .leaf)) .leaf)) (.x (.x (.y
      (.z (.x (.y .leaf .leaf) .leaf) (.y .leaf .leaf)) (.x (.x (.z (.y .leaf .leaf) .leaf) .leaf)
      .leaf)) .leaf) .leaf)) (.z .leaf .leaf)) (.x (.x (.z (.y (.z .leaf (.x .leaf .leaf)) .leaf)
      (.y (.x (.x (.x (.z (.y .leaf .leaf) .leaf) .leaf) .leaf) .leaf) (.z .leaf (.y (.x (.z .leaf
      .leaf) .leaf) .leaf)))) .leaf) .leaf)) ?_
  decide +kernel

lemma focus34 : Band.Clear (Hull.apply Hull.discard) ⟨0,4398046511104⟩ ⟨6597069766656,8796093022208⟩ ⟨0,52776558133248⟩ := by
  refine Band.checked
    (.z .leaf (.x .leaf .leaf)) ?_
  decide +kernel

lemma focus35 : Band.Clear (Hull.apply Hull.discard) ⟨4398046511104,8796093022208⟩ ⟨4398046511104,8796093022208⟩ ⟨0,52776558133248⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma focus36 : Band.Clear (Hull.apply Hull.discard) ⟨0,8796093022208⟩ ⟨4398046511104,8796093022208⟩ ⟨52776558133248,105553116266496⟩ := by
  refine Band.checked
    (.x (.x (.x (.y (.x (.z (.y (.x (.z (.y (.z .leaf .leaf) (.z .leaf .leaf)) (.y .leaf .leaf))
      .leaf) (.x (.z (.y (.z .leaf .leaf) (.z (.y .leaf .leaf) .leaf)) (.y .leaf .leaf)) .leaf))
      (.z (.y .leaf (.y .leaf .leaf)) .leaf)) .leaf) (.x (.z (.y (.x (.z (.y (.z .leaf .leaf)
      .leaf) (.y (.z .leaf .leaf) (.z .leaf .leaf))) .leaf) (.z .leaf (.y (.z .leaf (.y .leaf
      .leaf)) .leaf))) (.y (.z (.y .leaf (.z .leaf .leaf)) .leaf) (.z (.x (.y .leaf (.z .leaf
      .leaf)) .leaf) .leaf))) .leaf)) .leaf) .leaf) .leaf) ?_
  decide +kernel

lemma focus37 : Band.Clear (Hull.apply Hull.discard) ⟨0,8796093022208⟩ ⟨8796093022208,17592186044416⟩ ⟨0,105553116266496⟩ := by
  refine Band.checked
    (.z .leaf (.y (.x (.y (.z .leaf (.x (.x (.x (.y (.z (.z .leaf (.y .leaf .leaf)) .leaf) (.z
      .leaf (.y .leaf .leaf))) .leaf) .leaf) .leaf)) (.z .leaf (.x (.z .leaf (.z .leaf .leaf))
      .leaf))) .leaf) (.x (.y (.z .leaf .leaf) .leaf) .leaf))) ?_
  decide +kernel

theorem focus_fast : Band.Clear (Hull.apply Hull.discard) broad earlyBox angular := by
  refine Band.joinY ?_ ?_
  refine Band.joinY ?_ ?_
  refine Band.joinZ ?_ ?_
  refine Band.joinY ?_ ?_
  refine Band.joinX ?_ ?_
  refine Band.joinZ ?_ ?_
  exact focus1
  refine Band.joinY ?_ ?_
  exact focus2
  refine Band.joinX ?_ ?_
  exact focus3
  exact focus4
  exact focus5
  refine Band.joinX ?_ ?_
  refine Band.joinZ ?_ ?_
  refine Band.joinY ?_ ?_
  exact focus6
  refine Band.joinY ?_ ?_
  exact focus7
  refine Band.joinX ?_ ?_
  refine Band.joinZ ?_ ?_
  refine Band.joinX ?_ ?_
  refine Band.joinZ ?_ ?_
  refine Band.joinY ?_ ?_
  refine Band.joinX ?_ ?_
  exact focus8
  exact focus9
  exact focus10
  refine Band.joinY ?_ ?_
  refine Band.joinX ?_ ?_
  exact focus11
  refine Band.joinZ ?_ ?_
  exact focus12
  exact focus13
  exact focus14
  exact focus15
  refine Band.joinX ?_ ?_
  refine Band.joinZ ?_ ?_
  refine Band.joinY ?_ ?_
  exact focus16
  exact focus17
  exact focus18
  exact focus19
  exact focus20
  refine Band.joinY ?_ ?_
  refine Band.joinX ?_ ?_
  refine Band.joinZ ?_ ?_
  refine Band.joinY ?_ ?_
  refine Band.joinX ?_ ?_
  exact focus21
  exact focus22
  refine Band.joinX ?_ ?_
  exact focus23
  exact focus24
  exact focus25
  exact focus26
  refine Band.joinX ?_ ?_
  refine Band.joinZ ?_ ?_
  exact focus27
  exact focus28
  exact focus29
  exact focus30
  exact focus31
  refine Band.joinZ ?_ ?_
  refine Band.joinX ?_ ?_
  refine Band.joinY ?_ ?_
  refine Band.joinZ ?_ ?_
  exact focus32
  exact focus33
  exact focus34
  exact focus35
  exact focus36
  exact focus37

theorem focus_bound : Band.Clear discard broad earlyBox angular :=
  Hull.transfer Hull.band_discard focus_fast

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
