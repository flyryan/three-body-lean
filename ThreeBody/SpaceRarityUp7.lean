module

public import ThreeBody.SpaceRarityUp6

/-! # Positive second derivative at every stationary point (7/7) -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc

set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

lemma spring63 : Band.Clear recovers ⟨5497558138880,6597069766656⟩ ⟨1099511627776,2542620639232⟩ ⟨15942918602752,30786325577728⟩ := by
  refine Band.checked
    (.y (.z (.x (.y .leaf (.z .leaf .leaf)) (.y (.x (.z .leaf .leaf) .leaf) .leaf)) (.y .leaf
      .leaf)) .leaf) ?_
  decide +kernel

lemma spring64 : Band.Clear recovers ⟨4398046511104,6597069766656⟩ ⟨2542620639232,3985729650688⟩ ⟨1099511627776,30786325577728⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma spring65 : Band.Clear recovers ⟨6597069766656,8796093022208⟩ ⟨1099511627776,3985729650688⟩ ⟨1099511627776,30786325577728⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

theorem positive : Band.Clear recovers broad middle bearing := by
  refine Band.joinX ?_ ?_
  refine Band.joinX ?_ ?_
  refine Band.joinY ?_ ?_
  refine Band.joinZ ?_ ?_
  exact spring1
  refine Band.joinX ?_ ?_
  exact spring2
  refine Band.joinY ?_ ?_
  exact spring3
  exact spring4
  refine Band.joinZ ?_ ?_
  refine Band.joinX ?_ ?_
  refine Band.joinY ?_ ?_
  exact spring5
  exact spring6
  refine Band.joinY ?_ ?_
  refine Band.joinZ ?_ ?_
  exact spring7
  refine Band.joinX ?_ ?_
  exact spring8
  refine Band.joinY ?_ ?_
  exact spring9
  exact spring10
  refine Band.joinZ ?_ ?_
  exact spring11
  refine Band.joinX ?_ ?_
  exact spring12
  exact spring13
  refine Band.joinX ?_ ?_
  refine Band.joinY ?_ ?_
  exact spring14
  refine Band.joinZ ?_ ?_
  exact spring15
  exact spring16
  refine Band.joinY ?_ ?_
  refine Band.joinZ ?_ ?_
  refine Band.joinX ?_ ?_
  exact spring17
  refine Band.joinY ?_ ?_
  exact spring18
  exact spring19
  refine Band.joinX ?_ ?_
  exact spring20
  exact spring21
  refine Band.joinZ ?_ ?_
  exact spring22
  exact spring23
  refine Band.joinY ?_ ?_
  refine Band.joinZ ?_ ?_
  refine Band.joinX ?_ ?_
  refine Band.joinY ?_ ?_
  exact spring24
  refine Band.joinZ ?_ ?_
  exact spring25
  exact spring26
  refine Band.joinY ?_ ?_
  exact spring27
  refine Band.joinZ ?_ ?_
  exact spring28
  refine Band.joinX ?_ ?_
  refine Band.joinY ?_ ?_
  exact spring29
  exact spring30
  exact spring31
  refine Band.joinX ?_ ?_
  refine Band.joinY ?_ ?_
  refine Band.joinZ ?_ ?_
  exact spring32
  exact spring33
  refine Band.joinZ ?_ ?_
  refine Band.joinX ?_ ?_
  exact spring34
  refine Band.joinY ?_ ?_
  exact spring35
  exact spring36
  refine Band.joinX ?_ ?_
  refine Band.joinY ?_ ?_
  exact spring37
  exact spring38
  refine Band.joinY ?_ ?_
  refine Band.joinZ ?_ ?_
  exact spring39
  exact spring40
  exact spring41
  refine Band.joinY ?_ ?_
  refine Band.joinZ ?_ ?_
  exact spring42
  refine Band.joinX ?_ ?_
  exact spring43
  exact spring44
  refine Band.joinZ ?_ ?_
  exact spring45
  exact spring46
  refine Band.joinZ ?_ ?_
  refine Band.joinX ?_ ?_
  refine Band.joinY ?_ ?_
  refine Band.joinZ ?_ ?_
  refine Band.joinX ?_ ?_
  refine Band.joinY ?_ ?_
  exact spring47
  exact spring48
  exact spring49
  refine Band.joinX ?_ ?_
  refine Band.joinY ?_ ?_
  exact spring50
  exact spring51
  exact spring52
  exact spring53
  exact spring54
  refine Band.joinX ?_ ?_
  refine Band.joinY ?_ ?_
  refine Band.joinZ ?_ ?_
  exact spring55
  exact spring56
  exact spring57
  exact spring58
  refine Band.joinX ?_ ?_
  refine Band.joinY ?_ ?_
  refine Band.joinZ ?_ ?_
  refine Band.joinX ?_ ?_
  refine Band.joinY ?_ ?_
  exact spring59
  exact spring60
  exact spring61
  refine Band.joinX ?_ ?_
  exact spring62
  exact spring63
  exact spring64
  exact spring65

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
