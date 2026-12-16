module

public import ThreeBody.SpaceRarityRegion14

/-! # Sign certificates on the transition diagram (15/15) -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc

set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

lemma cellexcluded92 : Band.Clear exterior ⟨2199023255552,4398046511104⟩ ⟨2542620639232,3264175144960⟩ ⟨23364622090240,30786325577728⟩ := by
  refine Band.checked
    (.x (.y (.z (.x (.y (.z .leaf (.z .leaf .leaf)) .leaf) .leaf) .leaf) .leaf) (.y .leaf (.z
      .leaf .leaf))) ?_
  decide +kernel

lemma cellexcluded93 : Band.Clear exterior ⟨0,4398046511104⟩ ⟨3264175144960,3985729650688⟩ ⟨15942918602752,30786325577728⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma cellexcluded94 : Band.Clear exterior ⟨4398046511104,6597069766656⟩ ⟨1099511627776,2542620639232⟩ ⟨1099511627776,15942918602752⟩ := by
  refine Band.checked
    (.y (.z .leaf (.x (.y (.z (.z .leaf (.y .leaf (.y .leaf .leaf))) (.y .leaf (.z .leaf .leaf)))
      (.z .leaf (.x (.y (.y .leaf (.z .leaf .leaf)) (.z .leaf (.y .leaf .leaf))) (.y (.z .leaf
      .leaf) (.y .leaf .leaf))))) (.y (.y .leaf .leaf) .leaf))) .leaf) ?_
  decide +kernel

lemma cellexcluded95 : Band.Clear exterior ⟨4398046511104,6597069766656⟩ ⟨1099511627776,2542620639232⟩ ⟨15942918602752,30786325577728⟩ := by
  refine Band.checked
    (.y (.z (.x (.y (.y .leaf (.z .leaf .leaf)) (.x (.z (.y (.z .leaf .leaf) .leaf) .leaf) .leaf))
      (.y .leaf (.y .leaf .leaf))) (.x (.y (.z .leaf .leaf) .leaf) (.y .leaf .leaf))) (.x (.z (.y
      (.z (.x (.y .leaf .leaf) .leaf) (.x .leaf .leaf)) (.x .leaf .leaf)) (.y .leaf .leaf))
      .leaf)) ?_
  decide +kernel

lemma cellexcluded96 : Band.Clear exterior ⟨6597069766656,8796093022208⟩ ⟨1099511627776,2542620639232⟩ ⟨1099511627776,30786325577728⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma cellexcluded97 : Band.Clear exterior ⟨4398046511104,8796093022208⟩ ⟨2542620639232,3985729650688⟩ ⟨1099511627776,30786325577728⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

theorem cert_excluded : Band.Clear exterior broad middle bearing := by
  refine Band.joinX ?_ ?_
  refine Band.joinY ?_ ?_
  refine Band.joinZ ?_ ?_
  exact cellexcluded1
  refine Band.joinX ?_ ?_
  refine Band.joinY ?_ ?_
  exact cellexcluded2
  refine Band.joinX ?_ ?_
  exact cellexcluded3
  refine Band.joinZ ?_ ?_
  exact cellexcluded4
  refine Band.joinY ?_ ?_
  exact cellexcluded5
  refine Band.joinZ ?_ ?_
  refine Band.joinX ?_ ?_
  exact cellexcluded6
  refine Band.joinY ?_ ?_
  exact cellexcluded7
  refine Band.joinZ ?_ ?_
  exact cellexcluded8
  refine Band.joinX ?_ ?_
  exact cellexcluded9
  refine Band.joinY ?_ ?_
  exact cellexcluded10
  refine Band.joinZ ?_ ?_
  exact cellexcluded11
  refine Band.joinX ?_ ?_
  exact cellexcluded12
  refine Band.joinY ?_ ?_
  exact cellexcluded13
  exact cellexcluded14
  refine Band.joinX ?_ ?_
  exact cellexcluded15
  refine Band.joinY ?_ ?_
  exact cellexcluded16
  refine Band.joinZ ?_ ?_
  refine Band.joinX ?_ ?_
  exact cellexcluded17
  refine Band.joinY ?_ ?_
  exact cellexcluded18
  exact cellexcluded19
  exact cellexcluded20
  refine Band.joinY ?_ ?_
  refine Band.joinZ ?_ ?_
  refine Band.joinX ?_ ?_
  exact cellexcluded21
  exact cellexcluded22
  exact cellexcluded23
  refine Band.joinZ ?_ ?_
  refine Band.joinX ?_ ?_
  refine Band.joinY ?_ ?_
  refine Band.joinZ ?_ ?_
  exact cellexcluded24
  refine Band.joinX ?_ ?_
  exact cellexcluded25
  refine Band.joinY ?_ ?_
  exact cellexcluded26
  refine Band.joinZ ?_ ?_
  exact cellexcluded27
  refine Band.joinX ?_ ?_
  refine Band.joinY ?_ ?_
  exact cellexcluded28
  refine Band.joinZ ?_ ?_
  exact cellexcluded29
  exact cellexcluded30
  exact cellexcluded31
  exact cellexcluded32
  refine Band.joinY ?_ ?_
  refine Band.joinZ ?_ ?_
  exact cellexcluded33
  exact cellexcluded34
  exact cellexcluded35
  refine Band.joinX ?_ ?_
  refine Band.joinY ?_ ?_
  refine Band.joinZ ?_ ?_
  refine Band.joinX ?_ ?_
  exact cellexcluded36
  refine Band.joinY ?_ ?_
  exact cellexcluded37
  exact cellexcluded38
  exact cellexcluded39
  refine Band.joinZ ?_ ?_
  refine Band.joinX ?_ ?_
  refine Band.joinY ?_ ?_
  refine Band.joinZ ?_ ?_
  refine Band.joinX ?_ ?_
  refine Band.joinY ?_ ?_
  exact cellexcluded40
  refine Band.joinZ ?_ ?_
  exact cellexcluded41
  refine Band.joinX ?_ ?_
  exact cellexcluded42
  refine Band.joinY ?_ ?_
  exact cellexcluded43
  refine Band.joinZ ?_ ?_
  exact cellexcluded44
  exact cellexcluded45
  refine Band.joinY ?_ ?_
  refine Band.joinZ ?_ ?_
  refine Band.joinX ?_ ?_
  exact cellexcluded46
  refine Band.joinY ?_ ?_
  exact cellexcluded47
  exact cellexcluded48
  exact cellexcluded49
  refine Band.joinZ ?_ ?_
  exact cellexcluded50
  refine Band.joinX ?_ ?_
  refine Band.joinY ?_ ?_
  exact cellexcluded51
  exact cellexcluded52
  exact cellexcluded53
  refine Band.joinX ?_ ?_
  refine Band.joinY ?_ ?_
  exact cellexcluded54
  refine Band.joinZ ?_ ?_
  exact cellexcluded55
  exact cellexcluded56
  exact cellexcluded57
  refine Band.joinZ ?_ ?_
  refine Band.joinY ?_ ?_
  refine Band.joinZ ?_ ?_
  exact cellexcluded58
  refine Band.joinY ?_ ?_
  refine Band.joinZ ?_ ?_
  exact cellexcluded59
  refine Band.joinX ?_ ?_
  refine Band.joinX ?_ ?_
  exact cellexcluded60
  exact cellexcluded61
  exact cellexcluded62
  exact cellexcluded63
  exact cellexcluded64
  refine Band.joinX ?_ ?_
  refine Band.joinY ?_ ?_
  refine Band.joinZ ?_ ?_
  refine Band.joinX ?_ ?_
  refine Band.joinY ?_ ?_
  exact cellexcluded65
  refine Band.joinZ ?_ ?_
  refine Band.joinX ?_ ?_
  exact cellexcluded66
  exact cellexcluded67
  exact cellexcluded68
  exact cellexcluded69
  exact cellexcluded70
  exact cellexcluded71
  exact cellexcluded72
  exact cellexcluded73
  exact cellexcluded74
  exact cellexcluded75
  refine Band.joinZ ?_ ?_
  exact cellexcluded76
  refine Band.joinY ?_ ?_
  refine Band.joinZ ?_ ?_
  exact cellexcluded77
  refine Band.joinX ?_ ?_
  refine Band.joinX ?_ ?_
  exact cellexcluded78
  refine Band.joinY ?_ ?_
  refine Band.joinZ ?_ ?_
  exact cellexcluded79
  refine Band.joinX ?_ ?_
  refine Band.joinY ?_ ?_
  exact cellexcluded80
  exact cellexcluded81
  refine Band.joinY ?_ ?_
  refine Band.joinZ ?_ ?_
  refine Band.joinX ?_ ?_
  refine Band.joinY ?_ ?_
  exact cellexcluded82
  exact cellexcluded83
  exact cellexcluded84
  exact cellexcluded85
  exact cellexcluded86
  refine Band.joinZ ?_ ?_
  exact cellexcluded87
  refine Band.joinX ?_ ?_
  refine Band.joinY ?_ ?_
  refine Band.joinZ ?_ ?_
  exact cellexcluded88
  exact cellexcluded89
  exact cellexcluded90
  exact cellexcluded91
  exact cellexcluded92
  exact cellexcluded93
  refine Band.joinY ?_ ?_
  refine Band.joinX ?_ ?_
  refine Band.joinZ ?_ ?_
  exact cellexcluded94
  exact cellexcluded95
  exact cellexcluded96
  exact cellexcluded97

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
