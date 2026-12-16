module

public import ThreeBody.SpaceRarityRegion4

/-! # Sign certificates on the transition diagram (5/15) -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc

set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

lemma cellbefore19 : Band.Clear spanLow ⟨2886218022912,3023656976384⟩ ⟨2181843386368,2226940542976⟩ ⟨20581483282432,21509196218368⟩ := by
  refine Band.checked
    (.z (.x (.y (.x .leaf (.z (.x .leaf .leaf) (.x (.y .leaf (.z .leaf (.z .leaf .leaf))) .leaf)))
      (.z (.x (.y .leaf .leaf) (.y (.y .leaf .leaf) (.z .leaf .leaf))) (.x (.x .leaf (.y (.z .leaf
      (.y .leaf .leaf)) (.y .leaf .leaf))) (.y (.x (.z (.y .leaf .leaf) (.y .leaf .leaf)) .leaf)
      (.z (.y .leaf .leaf) (.y .leaf .leaf)))))) (.y .leaf .leaf)) (.y .leaf (.x (.z (.z (.x (.x
      .leaf (.y (.y .leaf .leaf) (.y .leaf .leaf))) (.y (.x (.y .leaf (.z .leaf .leaf)) .leaf) (.x
      (.y (.z .leaf .leaf) .leaf) .leaf))) .leaf) .leaf) .leaf))) ?_
  decide +kernel

lemma cellbefore20 : Band.Clear spanLow ⟨2886218022912,3023656976384⟩ ⟨2226940542976,2272037699584⟩ ⟨20581483282432,21509196218368⟩ := by
  refine Band.checked
    (.z (.x (.y (.z (.y .leaf .leaf) (.x (.y (.z .leaf .leaf) .leaf) (.y (.z .leaf .leaf) .leaf)))
      (.x (.z .leaf .leaf) .leaf)) .leaf) (.x (.y (.x (.x .leaf (.z (.x .leaf .leaf) .leaf))
      .leaf) .leaf) .leaf)) ?_
  decide +kernel

lemma cellbefore21 : Band.Clear spanLow ⟨2748779069440,3023656976384⟩ ⟨2272037699584,2362232012800⟩ ⟨19653770346496,21509196218368⟩ := by
  refine Band.checked
    (.z (.x .leaf (.y (.z (.y .leaf .leaf) (.x (.y (.z .leaf .leaf) .leaf) .leaf)) (.z .leaf
      .leaf))) (.x .leaf (.y (.z (.x .leaf .leaf) .leaf) .leaf))) ?_
  decide +kernel

lemma cellbefore22 : Band.Clear spanLow ⟨3023656976384,3298534883328⟩ ⟨2181843386368,2362232012800⟩ ⟨19653770346496,21509196218368⟩ := by
  refine Band.checked
    (.y .leaf .leaf) ?_
  decide +kernel

lemma cellbefore23 : Band.Clear spanLow ⟨2748779069440,3298534883328⟩ ⟨2181843386368,2362232012800⟩ ⟨21509196218368,23364622090240⟩ := by
  refine Band.checked
    (.x (.y (.z (.y .leaf (.x .leaf (.y .leaf .leaf))) .leaf) (.x (.y .leaf .leaf) .leaf)) .leaf)
      ?_
  decide +kernel

lemma cellbefore24 : Band.Clear spanLow ⟨2748779069440,3298534883328⟩ ⟨2362232012800,2542620639232⟩ ⟨19653770346496,23364622090240⟩ := by
  refine Band.checked
    (.z (.x (.y (.x .leaf .leaf) .leaf) .leaf) .leaf) ?_
  decide +kernel

lemma cellbefore25 : Band.Clear spanLow ⟨3298534883328,4398046511104⟩ ⟨1821066133504,2542620639232⟩ ⟨15942918602752,23364622090240⟩ := by
  refine Band.checked
    (.y .leaf (.y .leaf .leaf)) ?_
  decide +kernel

lemma cellbefore26 : Band.Clear spanLow ⟨2199023255552,4398046511104⟩ ⟨1821066133504,2542620639232⟩ ⟨23364622090240,30786325577728⟩ := by
  refine Band.checked
    (.y .leaf (.x (.z (.y .leaf (.x .leaf .leaf)) .leaf) .leaf)) ?_
  decide +kernel

lemma cellbefore27 : Band.Clear spanLow ⟨0,2199023255552⟩ ⟨2542620639232,2903397892096⟩ ⟨1099511627776,30786325577728⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma cellbefore28 : Band.Clear spanLow ⟨2199023255552,2748779069440⟩ ⟨2542620639232,2723009265664⟩ ⟨1099511627776,8521215115264⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma cellbefore29 : Band.Clear spanLow ⟨2748779069440,3298534883328⟩ ⟨2542620639232,2632814952448⟩ ⟨1099511627776,4810363371520⟩ := by
  refine Band.checked
    (.x .leaf (.z (.z .leaf (.x (.y (.z .leaf .leaf) .leaf) .leaf)) (.z (.x (.y (.y .leaf .leaf)
      .leaf) (.y .leaf .leaf)) (.x (.y (.x .leaf (.y (.z .leaf (.z .leaf .leaf)) .leaf)) .leaf)
      (.y (.x (.y (.x (.y (.x (.z (.x .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)
      .leaf))))) ?_
  decide +kernel

lemma cellbefore30 : Band.Clear spanLow ⟨2748779069440,3023656976384⟩ ⟨2542620639232,2632814952448⟩ ⟨4810363371520,8521215115264⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma cellbefore31 : Band.Clear spanLow ⟨3023656976384,3298534883328⟩ ⟨2542620639232,2632814952448⟩ ⟨4810363371520,6665789243392⟩ := by
  refine Band.checked
    (.z (.x (.x .leaf (.y (.x .leaf (.z (.y .leaf .leaf) .leaf)) (.y .leaf .leaf))) (.y (.x (.z
      (.y (.x .leaf .leaf) .leaf) (.y (.x .leaf .leaf) (.z .leaf (.x .leaf .leaf)))) .leaf)
      .leaf)) (.x (.x .leaf (.y (.y (.x .leaf (.z .leaf .leaf)) .leaf) (.y .leaf .leaf))) (.y (.x
      (.z (.y .leaf (.x .leaf .leaf)) .leaf) .leaf) .leaf))) ?_
  decide +kernel

lemma cellbefore32 : Band.Clear spanLow ⟨3023656976384,3298534883328⟩ ⟨2542620639232,2632814952448⟩ ⟨6665789243392,8521215115264⟩ := by
  refine Band.checked
    (.z (.x (.y (.x .leaf (.y (.x (.z .leaf .leaf) .leaf) .leaf)) (.x .leaf .leaf)) (.y (.x .leaf
      .leaf) (.x (.y .leaf .leaf) .leaf))) (.x (.y (.x .leaf (.z .leaf .leaf)) (.z .leaf .leaf))
      (.y .leaf (.x .leaf .leaf)))) ?_
  decide +kernel

lemma cellbefore33 : Band.Clear spanLow ⟨2748779069440,3298534883328⟩ ⟨2632814952448,2723009265664⟩ ⟨1099511627776,8521215115264⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma cellbefore34 : Band.Clear spanLow ⟨3298534883328,4398046511104⟩ ⟨2542620639232,2723009265664⟩ ⟨1099511627776,8521215115264⟩ := by
  refine Band.checked
    (.z .leaf (.x (.z .leaf (.y .leaf .leaf)) .leaf)) ?_
  decide +kernel

lemma cellbefore35 : Band.Clear spanLow ⟨2199023255552,4398046511104⟩ ⟨2542620639232,2723009265664⟩ ⟨8521215115264,15942918602752⟩ := by
  refine Band.checked
    (.x (.x .leaf (.y (.z (.z (.x .leaf (.x (.z (.y (.x .leaf .leaf) .leaf) (.y (.x (.z .leaf
      .leaf) .leaf) .leaf)) .leaf)) (.x .leaf (.z (.z .leaf .leaf) .leaf))) (.z (.x (.z .leaf
      .leaf) .leaf) (.x (.y .leaf .leaf) .leaf))) .leaf)) (.x (.x (.y (.z .leaf .leaf) .leaf)
      .leaf) .leaf)) ?_
  decide +kernel

lemma cellbefore36 : Band.Clear spanLow ⟨2199023255552,4398046511104⟩ ⟨2723009265664,2903397892096⟩ ⟨1099511627776,15942918602752⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma cellbefore37 : Band.Clear spanLow ⟨2199023255552,4398046511104⟩ ⟨2542620639232,2903397892096⟩ ⟨15942918602752,30786325577728⟩ := by
  refine Band.checked
    (.y (.z (.x (.x .leaf (.z (.z (.x (.x .leaf .leaf) .leaf) .leaf) .leaf)) (.x .leaf .leaf)) (.x
      (.x .leaf .leaf) .leaf)) .leaf) ?_
  decide +kernel

lemma cellbefore38 : Band.Clear spanLow ⟨0,4398046511104⟩ ⟨2903397892096,3264175144960⟩ ⟨1099511627776,30786325577728⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma cellbefore39 : Band.Clear spanLow ⟨0,4398046511104⟩ ⟨3264175144960,3985729650688⟩ ⟨1099511627776,30786325577728⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma cellbefore40 : Band.Clear spanLow ⟨4398046511104,8796093022208⟩ ⟨1099511627776,3985729650688⟩ ⟨1099511627776,30786325577728⟩ := by
  refine Band.checked
    (.y .leaf .leaf) ?_
  decide +kernel

theorem cert_before : Band.Clear spanLow broad middle bearing := by
  refine Band.joinX ?_ ?_
  refine Band.joinY ?_ ?_
  refine Band.joinY ?_ ?_
  exact cellbefore1
  refine Band.joinZ ?_ ?_
  refine Band.joinX ?_ ?_
  exact cellbefore2
  refine Band.joinZ ?_ ?_
  refine Band.joinX ?_ ?_
  refine Band.joinY ?_ ?_
  exact cellbefore3
  refine Band.joinZ ?_ ?_
  exact cellbefore4
  exact cellbefore5
  exact cellbefore6
  refine Band.joinX ?_ ?_
  refine Band.joinY ?_ ?_
  exact cellbefore7
  refine Band.joinZ ?_ ?_
  exact cellbefore8
  exact cellbefore9
  exact cellbefore10
  refine Band.joinX ?_ ?_
  exact cellbefore11
  refine Band.joinZ ?_ ?_
  refine Band.joinX ?_ ?_
  refine Band.joinY ?_ ?_
  exact cellbefore12
  refine Band.joinZ ?_ ?_
  refine Band.joinX ?_ ?_
  exact cellbefore13
  refine Band.joinY ?_ ?_
  exact cellbefore14
  exact cellbefore15
  refine Band.joinX ?_ ?_
  exact cellbefore16
  refine Band.joinY ?_ ?_
  refine Band.joinZ ?_ ?_
  refine Band.joinX ?_ ?_
  refine Band.joinY ?_ ?_
  refine Band.joinZ ?_ ?_
  exact cellbefore17
  refine Band.joinX ?_ ?_
  exact cellbefore18
  refine Band.joinY ?_ ?_
  exact cellbefore19
  exact cellbefore20
  exact cellbefore21
  exact cellbefore22
  exact cellbefore23
  exact cellbefore24
  exact cellbefore25
  exact cellbefore26
  refine Band.joinY ?_ ?_
  refine Band.joinY ?_ ?_
  refine Band.joinX ?_ ?_
  exact cellbefore27
  refine Band.joinZ ?_ ?_
  refine Band.joinY ?_ ?_
  refine Band.joinZ ?_ ?_
  refine Band.joinX ?_ ?_
  refine Band.joinX ?_ ?_
  exact cellbefore28
  refine Band.joinY ?_ ?_
  refine Band.joinZ ?_ ?_
  exact cellbefore29
  refine Band.joinX ?_ ?_
  exact cellbefore30
  refine Band.joinZ ?_ ?_
  exact cellbefore31
  exact cellbefore32
  exact cellbefore33
  exact cellbefore34
  exact cellbefore35
  exact cellbefore36
  exact cellbefore37
  exact cellbefore38
  exact cellbefore39
  exact cellbefore40

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
