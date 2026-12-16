module

public import ThreeBody.SpaceRarityMasks

/-! # Sign certificates for the velocity constraints (1/1) -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc

set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

lemma cellouter1 : Band.Clear outerTest ⟨0,8796093022208⟩ ⟨0,9382499223689⟩ ⟨0,105553116266496⟩ := by
  refine Band.checked
    (.z .leaf (.z .leaf (.y (.x (.y (.z (.z .leaf (.x (.z .leaf .leaf) (.z .leaf .leaf))) .leaf)
      (.x (.z (.x (.z .leaf (.x (.z .leaf (.y .leaf .leaf)) .leaf)) .leaf) .leaf) .leaf)) (.y (.z
      (.y (.z .leaf .leaf) .leaf) .leaf) .leaf)) (.x (.x (.x (.x (.y (.z (.z .leaf (.z .leaf (.x
      (.y (.y .leaf .leaf) (.z .leaf .leaf)) .leaf))) .leaf) (.x (.z (.z .leaf (.z .leaf (.y (.z
      .leaf (.y .leaf .leaf)) (.z .leaf (.y .leaf (.y .leaf .leaf)))))) (.y .leaf .leaf)) .leaf))
      .leaf) .leaf) .leaf) .leaf)))) ?_
  decide +kernel

theorem cert_outer : Band.Clear outerTest broad tickBox angular := by
  exact cellouter1

lemma celllower1 : Band.Clear lowerTest ⟨0,8796093022208⟩ ⟨0,9382499223689⟩ ⟨0,105553116266496⟩ := by
  refine Band.checked
    (.z (.z .leaf (.y (.x .leaf (.y .leaf (.x .leaf .leaf))) (.x .leaf .leaf))) (.z (.y (.x (.y
      (.z .leaf (.z (.x .leaf (.y .leaf .leaf)) .leaf)) (.x (.z .leaf (.z .leaf .leaf)) .leaf))
      (.y (.y (.y (.z .leaf (.z (.x .leaf (.z .leaf (.y .leaf .leaf))) .leaf)) .leaf) .leaf)
      .leaf)) (.x (.x (.z .leaf (.x (.z (.y .leaf .leaf) .leaf) .leaf)) .leaf) .leaf)) .leaf)) ?_
  decide +kernel

theorem cert_lower : Band.Clear lowerTest broad tickBox angular := by
  exact celllower1

lemma cellnearEdge1 : Band.Clear coverTest ⟨0,8796093022208⟩ ⟨0,9382499223689⟩ ⟨0,105553116266496⟩ := by
  refine Band.checked
    (.z .leaf (.y .leaf (.x (.x (.x (.z (.z .leaf (.x (.y (.y .leaf (.x (.x (.z (.y (.z .leaf (.y
      .leaf .leaf)) .leaf) (.y .leaf (.z .leaf (.y .leaf .leaf)))) .leaf) .leaf)) (.y (.x (.x (.z
      (.y (.z .leaf .leaf) .leaf) (.y .leaf (.z .leaf .leaf))) .leaf) .leaf) .leaf)) .leaf)) (.y
      .leaf (.z (.x (.x (.y (.x (.z (.y (.z .leaf (.y .leaf .leaf)) .leaf) (.y .leaf (.z .leaf (.y
      .leaf .leaf)))) .leaf) (.z (.y (.z (.y .leaf .leaf) .leaf) .leaf) .leaf)) .leaf) .leaf)
      .leaf))) .leaf) .leaf) (.z .leaf .leaf)))) ?_
  decide +kernel

theorem cert_nearEdge : Band.Clear coverTest broad tickBox angular := by
  exact cellnearEdge1

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
