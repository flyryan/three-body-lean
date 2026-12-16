module

public import ThreeBody.SpaceRarityRegion13

/-! # Sign certificates on the transition diagram (14/15) -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc

set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

lemma cellexcluded78 : Band.Clear exterior ⟨0,1099511627776⟩ ⟨2542620639232,3264175144960⟩ ⟨23364622090240,30786325577728⟩ := by
  refine Band.checked
    (.y .leaf (.z .leaf (.x .leaf (.x .leaf (.y (.z .leaf (.y .leaf (.z .leaf .leaf))) (.z .leaf
      (.y (.z .leaf .leaf) (.z .leaf .leaf)))))))) ?_
  decide +kernel

lemma cellexcluded79 : Band.Clear exterior ⟨1099511627776,2199023255552⟩ ⟨2542620639232,2903397892096⟩ ⟨23364622090240,27075473833984⟩ := by
  refine Band.checked
    (.x (.x .leaf (.y .leaf (.z .leaf (.y .leaf (.y .leaf .leaf))))) (.y (.z .leaf (.y (.z .leaf
      (.y (.z .leaf (.x (.x .leaf (.z .leaf .leaf)) (.x (.x (.y (.z (.y .leaf .leaf) (.y .leaf
      .leaf)) (.z .leaf (.y .leaf .leaf))) (.y (.z (.y .leaf .leaf) (.y .leaf .leaf)) (.z .leaf
      (.y .leaf .leaf)))) .leaf))) .leaf)) .leaf)) (.z .leaf (.y .leaf (.y .leaf .leaf))))) ?_
  decide +kernel

lemma cellexcluded80 : Band.Clear exterior ⟨1099511627776,1649267441664⟩ ⟨2542620639232,2723009265664⟩ ⟨27075473833984,30786325577728⟩ := by
  refine Band.checked
    (.x .leaf (.z (.y .leaf (.z .leaf (.x .leaf (.y .leaf (.z .leaf (.y .leaf .leaf)))))) (.y (.z
      .leaf (.y .leaf .leaf)) (.z (.x .leaf (.y (.z .leaf .leaf) (.z .leaf .leaf))) (.y .leaf
      .leaf))))) ?_
  decide +kernel

lemma cellexcluded81 : Band.Clear exterior ⟨1099511627776,1649267441664⟩ ⟨2723009265664,2903397892096⟩ ⟨27075473833984,30786325577728⟩ := by
  refine Band.checked
    (.z (.x (.z .leaf .leaf) (.y (.z .leaf (.y (.x .leaf (.z .leaf (.y .leaf .leaf))) .leaf)) (.y
      .leaf (.y .leaf (.z (.x (.z (.z .leaf .leaf) .leaf) (.z (.z .leaf (.x .leaf .leaf)) (.x
      .leaf .leaf))) (.z .leaf .leaf)))))) (.x (.x .leaf (.y (.z .leaf .leaf) (.z (.y .leaf .leaf)
      (.y .leaf .leaf)))) (.y (.z (.x (.x .leaf (.y (.z .leaf .leaf) (.z .leaf .leaf))) (.y (.z
      .leaf .leaf) (.z .leaf .leaf))) (.y .leaf .leaf)) (.z (.x (.y (.z .leaf .leaf) (.z .leaf
      .leaf)) (.x (.y (.z .leaf .leaf) .leaf) .leaf)) (.y .leaf .leaf))))) ?_
  decide +kernel

lemma cellexcluded82 : Band.Clear exterior ⟨1649267441664,1924145348608⟩ ⟨2542620639232,2632814952448⟩ ⟨27075473833984,28930899705856⟩ := by
  refine Band.checked
    (.z (.x (.y .leaf .leaf) (.y (.z (.x .leaf (.x .leaf (.y (.z .leaf .leaf) (.y .leaf .leaf))))
      (.y .leaf .leaf)) (.z (.x (.y .leaf (.z .leaf .leaf)) (.y (.y .leaf .leaf) (.z .leaf
      .leaf))) (.x (.y .leaf (.z .leaf .leaf)) (.y .leaf (.z .leaf .leaf)))))) (.x (.x .leaf (.y
      (.z .leaf .leaf) (.z (.y .leaf .leaf) (.y .leaf .leaf)))) (.y (.z (.y .leaf .leaf) (.x .leaf
      .leaf)) (.z (.y .leaf .leaf) (.y .leaf .leaf))))) ?_
  decide +kernel

lemma cellexcluded83 : Band.Clear exterior ⟨1649267441664,1924145348608⟩ ⟨2632814952448,2723009265664⟩ ⟨27075473833984,28930899705856⟩ := by
  refine Band.checked
    (.z (.y (.z .leaf (.x (.x .leaf (.y (.z .leaf .leaf) (.z .leaf .leaf))) (.x (.y (.z .leaf
      .leaf) (.z .leaf .leaf)) (.y (.z .leaf .leaf) .leaf)))) .leaf) (.x (.y (.z (.y .leaf .leaf)
      (.y .leaf .leaf)) (.z (.y .leaf .leaf) (.y .leaf .leaf))) (.x (.y (.z (.y .leaf .leaf) (.y
      .leaf .leaf)) (.z .leaf .leaf)) .leaf))) ?_
  decide +kernel

lemma cellexcluded84 : Band.Clear exterior ⟨1924145348608,2199023255552⟩ ⟨2542620639232,2723009265664⟩ ⟨27075473833984,28930899705856⟩ := by
  refine Band.checked
    (.x (.y (.z (.y (.z (.x (.y (.y .leaf .leaf) (.y .leaf .leaf)) (.y (.z .leaf .leaf) .leaf))
      (.y .leaf .leaf)) (.x (.z (.x (.y (.y .leaf .leaf) .leaf) .leaf) .leaf) .leaf)) (.y (.y
      .leaf .leaf) .leaf)) (.z .leaf .leaf)) .leaf) ?_
  decide +kernel

lemma cellexcluded85 : Band.Clear exterior ⟨1649267441664,2199023255552⟩ ⟨2542620639232,2723009265664⟩ ⟨28930899705856,30786325577728⟩ := by
  refine Band.checked
    (.x (.y (.z (.x (.y (.z .leaf .leaf) (.z .leaf .leaf)) (.y (.z .leaf .leaf) (.z .leaf .leaf)))
      (.y .leaf .leaf)) (.z (.x (.y (.z .leaf .leaf) (.z .leaf .leaf)) .leaf) (.y .leaf .leaf)))
      (.y .leaf .leaf)) ?_
  decide +kernel

lemma cellexcluded86 : Band.Clear exterior ⟨1649267441664,2199023255552⟩ ⟨2723009265664,2903397892096⟩ ⟨27075473833984,30786325577728⟩ := by
  refine Band.checked
    (.x (.z (.y (.z .leaf (.x (.y (.z .leaf (.y .leaf .leaf)) .leaf) .leaf)) (.z (.y .leaf .leaf)
      .leaf)) (.y (.z (.x (.y (.z .leaf .leaf) .leaf) .leaf) .leaf) .leaf)) .leaf) ?_
  decide +kernel

lemma cellexcluded87 : Band.Clear exterior ⟨1099511627776,2199023255552⟩ ⟨2903397892096,3264175144960⟩ ⟨23364622090240,27075473833984⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

lemma cellexcluded88 : Band.Clear exterior ⟨1099511627776,1649267441664⟩ ⟨2903397892096,3083786518528⟩ ⟨27075473833984,28930899705856⟩ := by
  refine Band.checked
    (.x (.y (.x .leaf (.z (.y .leaf .leaf) (.y (.z .leaf .leaf) (.z .leaf .leaf)))) (.z .leaf (.x
      (.y .leaf .leaf) (.y (.z .leaf .leaf) (.z .leaf .leaf))))) (.y (.z (.y (.z .leaf (.x (.y
      .leaf .leaf) (.x (.y .leaf .leaf) .leaf))) .leaf) (.x (.y (.z (.y .leaf .leaf) .leaf) (.z
      (.y .leaf .leaf) .leaf)) (.z .leaf .leaf))) (.z .leaf (.x (.y (.z (.y .leaf .leaf) .leaf)
      .leaf) .leaf)))) ?_
  decide +kernel

lemma cellexcluded89 : Band.Clear exterior ⟨1099511627776,1649267441664⟩ ⟨2903397892096,3083786518528⟩ ⟨28930899705856,30786325577728⟩ := by
  refine Band.checked
    (.x (.y (.z (.y .leaf .leaf) (.y .leaf .leaf)) (.z (.y .leaf .leaf) (.y .leaf .leaf))) (.x (.y
      (.z (.y (.z .leaf .leaf) (.z .leaf .leaf)) (.y .leaf .leaf)) (.z .leaf .leaf)) .leaf)) ?_
  decide +kernel

lemma cellexcluded90 : Band.Clear exterior ⟨1099511627776,1649267441664⟩ ⟨3083786518528,3264175144960⟩ ⟨27075473833984,30786325577728⟩ := by
  refine Band.checked
    (.z .leaf (.x (.y (.z (.y .leaf .leaf) (.x .leaf .leaf)) (.z .leaf (.x .leaf .leaf))) .leaf))
      ?_
  decide +kernel

lemma cellexcluded91 : Band.Clear exterior ⟨1649267441664,2199023255552⟩ ⟨2903397892096,3264175144960⟩ ⟨27075473833984,30786325577728⟩ := by
  refine Band.checked
    (.z .leaf .leaf) ?_
  decide +kernel

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
