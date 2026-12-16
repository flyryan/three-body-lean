module

public import ThreeBody.SpaceRarityGram

/-! # Sign certificates on the transition diagram (1/1) -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc

set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

lemma cellpossible1 : Band.Clear projectionTest ⟨0,8796093022208⟩ ⟨1099511627776,3985729650688⟩ ⟨1099511627776,30786325577728⟩ := by
  refine Band.checked
    (.x (.y (.z (.x .leaf (.y (.x .leaf (.z .leaf .leaf)) (.z .leaf .leaf))) (.x (.y .leaf .leaf)
      (.y (.x (.z .leaf .leaf) .leaf) (.x .leaf (.z .leaf (.y .leaf .leaf)))))) (.z (.x .leaf (.x
      .leaf (.y .leaf .leaf))) (.x .leaf (.y (.z .leaf (.x .leaf .leaf)) (.z .leaf .leaf))))) (.y
      .leaf .leaf)) ?_
  decide +kernel

theorem cert_possible : Band.Clear projectionTest broad middle bearing := by
  exact cellpossible1

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
