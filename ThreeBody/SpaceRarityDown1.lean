module

public import ThreeBody.SpaceRaritySigns

/-! # Negative derivative at every moving root (1/1) -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc

set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

lemma fall1 : Band.Clear declines ⟨0,2199023255552⟩ ⟨1099511627776,3985729650688⟩ ⟨1099511627776,30786325577728⟩ := by
  refine Band.checked
    (.y (.x .leaf (.y (.z .leaf .leaf) (.z .leaf .leaf))) (.x (.y .leaf (.z (.x (.y .leaf (.x (.x
      .leaf .leaf) .leaf)) (.z .leaf .leaf)) (.x .leaf .leaf))) (.y (.z .leaf .leaf) (.z (.x .leaf
      .leaf) .leaf)))) ?_
  decide +kernel

lemma fall2 : Band.Clear declines ⟨2199023255552,4398046511104⟩ ⟨1099511627776,2542620639232⟩ ⟨1099511627776,30786325577728⟩ := by
  refine Band.checked
    (.x (.y (.z .leaf .leaf) (.z (.x .leaf .leaf) (.x .leaf .leaf))) (.y (.z (.x .leaf .leaf)
      .leaf) (.z (.x (.y .leaf .leaf) .leaf) (.x (.y .leaf .leaf) .leaf)))) ?_
  decide +kernel

lemma fall3 : Band.Clear declines ⟨2199023255552,3298534883328⟩ ⟨2542620639232,3985729650688⟩ ⟨1099511627776,30786325577728⟩ := by
  refine Band.checked
    (.y (.z (.x (.y .leaf .leaf) (.y (.z .leaf .leaf) (.z .leaf .leaf))) (.x (.y .leaf (.z .leaf
      .leaf)) (.z (.y .leaf (.x .leaf .leaf)) .leaf))) (.z (.x (.y .leaf .leaf) .leaf) (.x (.y (.z
      .leaf .leaf) .leaf) (.y (.z .leaf .leaf) .leaf)))) ?_
  decide +kernel

lemma fall4 : Band.Clear declines ⟨3298534883328,4398046511104⟩ ⟨2542620639232,3985729650688⟩ ⟨1099511627776,30786325577728⟩ := by
  refine Band.checked
    (.y (.z (.x (.y (.z .leaf .leaf) .leaf) .leaf) (.x (.z (.y .leaf .leaf) .leaf) (.y .leaf
      .leaf))) .leaf) ?_
  decide +kernel

lemma fall5 : Band.Clear declines ⟨4398046511104,8796093022208⟩ ⟨1099511627776,3985729650688⟩ ⟨1099511627776,30786325577728⟩ := by
  refine Band.checked
    (.x (.y .leaf .leaf) .leaf) ?_
  decide +kernel

theorem negative : Band.Clear declines broad middle bearing := by
  refine Band.joinX ?_ ?_
  refine Band.joinX ?_ ?_
  exact fall1
  refine Band.joinY ?_ ?_
  exact fall2
  refine Band.joinX ?_ ?_
  exact fall3
  exact fall4
  exact fall5

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
