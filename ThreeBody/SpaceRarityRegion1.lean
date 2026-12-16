module

public import ThreeBody.SpaceRarityGates

/-! # Sign certificates on the transition diagram (1/15) -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc

set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

lemma cellstart1 : Band.Clear under ⟨0,8796093022208⟩ ⟨1099511627776,3985729650688⟩ ⟨1099511627776,30786325577728⟩ := by
  refine Band.checked
    (.y (.x (.y .leaf (.y (.z (.x .leaf (.y .leaf (.x (.z .leaf (.z .leaf (.y .leaf .leaf)))
      .leaf))) (.z (.x .leaf (.x (.y .leaf (.y (.z (.x .leaf (.x .leaf .leaf)) (.x .leaf (.x (.y
      .leaf (.z .leaf (.z (.x .leaf (.z .leaf .leaf)) .leaf))) .leaf))) .leaf)) .leaf)) .leaf))
      .leaf)) .leaf) .leaf) ?_
  decide +kernel

theorem cert_start : Band.Clear under broad middle bearing := by
  exact cellstart1

lemma cellfinish1 : Band.Clear over ⟨0,8796093022208⟩ ⟨1099511627776,2542620639232⟩ ⟨1099511627776,30786325577728⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma cellfinish2 : Band.Clear over ⟨0,2199023255552⟩ ⟨2542620639232,2903397892096⟩ ⟨1099511627776,30786325577728⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma cellfinish3 : Band.Clear over ⟨2199023255552,4398046511104⟩ ⟨2542620639232,2903397892096⟩ ⟨1099511627776,15942918602752⟩ := by
  refine Band.checked
    (.y (.z (.x (.x .leaf (.y (.z (.x .leaf (.y .leaf (.x (.z .leaf (.z .leaf .leaf)) .leaf))) (.x
      .leaf (.y .leaf (.z (.y .leaf (.x (.z .leaf .leaf) .leaf)) (.y .leaf (.z (.x .leaf .leaf)
      (.x .leaf (.z .leaf .leaf)))))))) .leaf)) (.z .leaf (.x (.z .leaf (.x (.y (.y .leaf .leaf)
      .leaf) .leaf)) .leaf))) (.x (.x .leaf (.y (.z (.y .leaf (.x .leaf (.z (.z .leaf .leaf)
      .leaf))) (.y .leaf (.x (.z .leaf .leaf) .leaf))) .leaf)) (.x (.x (.y (.z (.x (.z (.y .leaf
      .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf))) .leaf) ?_
  decide +kernel

lemma cellfinish4 : Band.Clear over ⟨2199023255552,4398046511104⟩ ⟨2542620639232,2903397892096⟩ ⟨15942918602752,30786325577728⟩ := by
  refine Band.checked
    (.y (.z (.x (.x .leaf (.z (.z (.x (.x .leaf .leaf) .leaf) .leaf) .leaf)) (.x .leaf .leaf)) (.x
      (.x .leaf .leaf) .leaf)) .leaf) ?_
  decide +kernel

lemma cellfinish5 : Band.Clear over ⟨0,4398046511104⟩ ⟨2903397892096,3264175144960⟩ ⟨1099511627776,30786325577728⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma cellfinish6 : Band.Clear over ⟨0,4398046511104⟩ ⟨3264175144960,3985729650688⟩ ⟨1099511627776,30786325577728⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma cellfinish7 : Band.Clear over ⟨4398046511104,8796093022208⟩ ⟨2542620639232,3985729650688⟩ ⟨1099511627776,30786325577728⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

theorem cert_finish : Band.Clear over broad middle bearing := by
  refine Band.joinY ?_ ?_
  exact cellfinish1
  refine Band.joinX ?_ ?_
  refine Band.joinY ?_ ?_
  refine Band.joinY ?_ ?_
  refine Band.joinX ?_ ?_
  exact cellfinish2
  refine Band.joinZ ?_ ?_
  exact cellfinish3
  exact cellfinish4
  exact cellfinish5
  exact cellfinish6
  exact cellfinish7

lemma cellshort1 : Band.Clear betweenLines ⟨0,8796093022208⟩ ⟨1099511627776,3985729650688⟩ ⟨1099511627776,30786325577728⟩ := by
  refine Band.checked
    (.y (.y .leaf (.z .leaf (.x (.x .leaf (.y .leaf (.y (.z (.z .leaf (.x (.x .leaf (.y (.y .leaf
      (.z (.z .leaf (.x (.x .leaf (.z .leaf (.y .leaf .leaf))) .leaf)) (.x (.y .leaf (.x .leaf
      .leaf)) .leaf))) .leaf)) .leaf)) (.x (.z (.x .leaf (.z (.x (.y (.z (.x (.y .leaf (.z .leaf
      .leaf)) .leaf) .leaf) .leaf) .leaf) .leaf)) .leaf) .leaf)) .leaf))) (.x (.x (.y .leaf (.z
      (.x .leaf .leaf) .leaf)) .leaf) .leaf)))) .leaf) ?_
  decide +kernel

theorem cert_short : Band.Clear betweenLines broad middle bearing := by
  exact cellshort1

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
