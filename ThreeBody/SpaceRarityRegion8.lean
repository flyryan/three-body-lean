module

public import ThreeBody.SpaceRarityRegion7

/-! # Sign certificates on the transition diagram (8/15) -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc

set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

lemma cellbeyond33 : Band.Clear spanHigh ⟨1924145348608,2199023255552⟩ ⟨2542620639232,2723009265664⟩ ⟨23364622090240,25220047962112⟩ := by
  refine Band.checked
    (.y (.y .leaf (.y .leaf (.z (.z .leaf (.z .leaf .leaf)) (.x (.z (.x .leaf (.z (.y .leaf .leaf)
      (.y .leaf .leaf))) (.x .leaf (.z (.y .leaf .leaf) (.y .leaf .leaf)))) (.z (.x (.z (.y .leaf
      .leaf) .leaf) .leaf) .leaf))))) (.x (.y (.z (.z (.y .leaf .leaf) (.x (.y .leaf .leaf) (.y
      (.z .leaf .leaf) .leaf))) (.z (.x (.y .leaf (.z .leaf .leaf)) (.y (.z .leaf .leaf) .leaf))
      (.x (.y (.x .leaf (.z (.y .leaf .leaf) .leaf)) .leaf) .leaf))) .leaf) .leaf)) ?_
  decide +kernel

lemma cellbeyond34 : Band.Clear spanHigh ⟨1649267441664,2199023255552⟩ ⟨2542620639232,2723009265664⟩ ⟨25220047962112,27075473833984⟩ := by
  refine Band.checked
    (.y .leaf (.z (.x (.x .leaf (.y (.z (.x .leaf (.y .leaf (.x .leaf .leaf))) .leaf) (.x (.y (.z
      .leaf .leaf) .leaf) .leaf))) (.x (.y (.z (.x (.y (.y .leaf .leaf) .leaf) .leaf) .leaf)
      .leaf) .leaf)) .leaf)) ?_
  decide +kernel

lemma cellbeyond35 : Band.Clear spanHigh ⟨1649267441664,2199023255552⟩ ⟨2723009265664,2903397892096⟩ ⟨23364622090240,27075473833984⟩ := by
  refine Band.checked
    (.x (.y (.z (.z (.x .leaf (.y (.x .leaf .leaf) .leaf)) (.x (.y .leaf .leaf) .leaf)) (.x (.y
      (.x (.z .leaf (.z .leaf .leaf)) .leaf) .leaf) .leaf)) .leaf) .leaf) ?_
  decide +kernel

lemma cellbeyond36 : Band.Clear spanHigh ⟨1099511627776,2199023255552⟩ ⟨2542620639232,2903397892096⟩ ⟨27075473833984,30786325577728⟩ := by
  refine Band.checked
    (.y .leaf (.x (.z (.y .leaf (.z (.x .leaf (.x (.x .leaf .leaf) .leaf)) .leaf)) .leaf) .leaf))
      ?_
  decide +kernel

lemma cellbeyond37 : Band.Clear spanHigh ⟨1099511627776,2199023255552⟩ ⟨2903397892096,3264175144960⟩ ⟨23364622090240,30786325577728⟩ := by
  refine Band.checked
    (.x (.y (.z (.z (.x (.z .leaf .leaf) (.y (.z (.x .leaf .leaf) .leaf) .leaf)) (.x (.x .leaf (.y
      .leaf .leaf)) .leaf)) (.x (.z (.y (.x .leaf (.z (.y .leaf .leaf) .leaf)) .leaf) (.y .leaf
      .leaf)) .leaf)) .leaf) .leaf) ?_
  decide +kernel

lemma cellbeyond38 : Band.Clear spanHigh ⟨0,1099511627776⟩ ⟨3264175144960,3985729650688⟩ ⟨15942918602752,23364622090240⟩ := by
  refine Band.checked
    (.y (.x .leaf (.z (.y (.z .leaf .leaf) (.x .leaf (.z (.y (.z .leaf .leaf) .leaf) .leaf))) (.y
      (.x .leaf (.x (.z .leaf .leaf) .leaf)) (.x (.z .leaf (.z .leaf .leaf)) .leaf)))) (.z (.x (.y
      .leaf (.x .leaf (.z (.y .leaf (.z .leaf .leaf)) (.y .leaf .leaf)))) (.x (.x (.y (.z .leaf
      (.z .leaf .leaf)) (.z (.y (.z (.y .leaf .leaf) .leaf) .leaf) .leaf)) .leaf) .leaf)) (.x (.x
      .leaf (.y .leaf (.z (.y .leaf .leaf) (.y .leaf .leaf)))) (.y (.x (.x (.x (.z .leaf (.y .leaf
      .leaf)) .leaf) .leaf) .leaf) .leaf)))) ?_
  decide +kernel

lemma cellbeyond39 : Band.Clear spanHigh ⟨0,1099511627776⟩ ⟨3264175144960,3985729650688⟩ ⟨23364622090240,30786325577728⟩ := by
  refine Band.checked
    (.y (.z (.x .leaf (.y (.x .leaf (.z (.y (.x .leaf .leaf) .leaf) .leaf)) (.x (.z (.y .leaf (.x
      .leaf .leaf)) (.x .leaf .leaf)) .leaf))) (.x (.z .leaf .leaf) (.x (.y (.x .leaf (.z (.y
      .leaf .leaf) (.y .leaf .leaf))) (.x (.z (.y .leaf .leaf) (.y .leaf .leaf)) .leaf)) .leaf)))
      (.z (.x (.x .leaf (.y (.z .leaf (.y .leaf .leaf)) (.z (.y .leaf .leaf) .leaf))) (.y (.z (.x
      (.y (.x .leaf .leaf) .leaf) .leaf) .leaf) .leaf)) (.x (.x .leaf (.y (.z .leaf .leaf) (.z
      .leaf .leaf))) .leaf))) ?_
  decide +kernel

lemma cellbeyond40 : Band.Clear spanHigh ⟨1099511627776,2199023255552⟩ ⟨3264175144960,3985729650688⟩ ⟨15942918602752,30786325577728⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma cellbeyond41 : Band.Clear spanHigh ⟨2199023255552,4398046511104⟩ ⟨2542620639232,3985729650688⟩ ⟨15942918602752,30786325577728⟩ := by
  refine Band.checked
    (.y (.x (.y (.y (.z (.z (.x (.z (.y .leaf .leaf) (.x (.y (.z .leaf .leaf) (.z .leaf .leaf))
      (.y (.z .leaf .leaf) .leaf))) (.z (.y .leaf .leaf) .leaf)) (.x (.z (.x (.y (.y .leaf (.z
      .leaf .leaf)) (.x (.y (.z .leaf .leaf) .leaf) .leaf)) (.y (.y .leaf .leaf) .leaf)) (.x (.y
      (.y .leaf (.x (.y .leaf (.z .leaf .leaf)) .leaf)) .leaf) .leaf)) .leaf)) (.z (.x (.x (.y (.z
      (.y .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)) .leaf) .leaf) .leaf) .leaf) ?_
  decide +kernel

lemma cellbeyond42 : Band.Clear spanHigh ⟨4398046511104,8796093022208⟩ ⟨2542620639232,3985729650688⟩ ⟨1099511627776,30786325577728⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

theorem cert_beyond : Band.Clear spanHigh broad middle bearing := by
  refine Band.joinY ?_ ?_
  exact cellbeyond1
  refine Band.joinX ?_ ?_
  refine Band.joinZ ?_ ?_
  refine Band.joinX ?_ ?_
  refine Band.joinY ?_ ?_
  exact cellbeyond2
  refine Band.joinZ ?_ ?_
  refine Band.joinX ?_ ?_
  refine Band.joinY ?_ ?_
  exact cellbeyond3
  refine Band.joinZ ?_ ?_
  refine Band.joinZ ?_ ?_
  exact cellbeyond4
  refine Band.joinX ?_ ?_
  exact cellbeyond5
  refine Band.joinX ?_ ?_
  refine Band.joinY ?_ ?_
  exact cellbeyond6
  refine Band.joinX ?_ ?_
  refine Band.joinY ?_ ?_
  refine Band.joinZ ?_ ?_
  exact cellbeyond7
  exact cellbeyond8
  exact cellbeyond9
  exact cellbeyond10
  exact cellbeyond11
  refine Band.joinX ?_ ?_
  exact cellbeyond12
  refine Band.joinY ?_ ?_
  exact cellbeyond13
  refine Band.joinX ?_ ?_
  refine Band.joinX ?_ ?_
  refine Band.joinZ ?_ ?_
  refine Band.joinY ?_ ?_
  exact cellbeyond14
  exact cellbeyond15
  exact cellbeyond16
  exact cellbeyond17
  exact cellbeyond18
  exact cellbeyond19
  refine Band.joinX ?_ ?_
  refine Band.joinY ?_ ?_
  exact cellbeyond20
  refine Band.joinZ ?_ ?_
  refine Band.joinX ?_ ?_
  exact cellbeyond21
  exact cellbeyond22
  exact cellbeyond23
  exact cellbeyond24
  exact cellbeyond25
  refine Band.joinX ?_ ?_
  refine Band.joinY ?_ ?_
  refine Band.joinZ ?_ ?_
  refine Band.joinX ?_ ?_
  exact cellbeyond26
  refine Band.joinY ?_ ?_
  refine Band.joinZ ?_ ?_
  exact cellbeyond27
  exact cellbeyond28
  exact cellbeyond29
  refine Band.joinX ?_ ?_
  exact cellbeyond30
  refine Band.joinY ?_ ?_
  refine Band.joinZ ?_ ?_
  refine Band.joinX ?_ ?_
  exact cellbeyond31
  refine Band.joinY ?_ ?_
  refine Band.joinZ ?_ ?_
  refine Band.joinX ?_ ?_
  exact cellbeyond32
  exact cellbeyond33
  exact cellbeyond34
  exact cellbeyond35
  exact cellbeyond36
  exact cellbeyond37
  refine Band.joinX ?_ ?_
  refine Band.joinZ ?_ ?_
  exact cellbeyond38
  exact cellbeyond39
  exact cellbeyond40
  exact cellbeyond41
  exact cellbeyond42

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
