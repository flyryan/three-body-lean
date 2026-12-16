module

public import ThreeBody.SpatialMassBandRoots

/-! # A single closed interval with strictly nested endpoints -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
namespace MassBand
open Rarity.Arc Rarity.Opt
variable {q b c s t k r u v G x y e : ℝ} {N n i j : ℕ} {M : Masses}
variable {a d f w h z l o p : ℝ}

lemma Roots.low (g : Roots r x y) : 1<x := lt_trans (by norm_num) g.left
lemma Roots.high (g : Roots r x y) : 1<y := g.low.trans g.gap

lemma Roots.left_ok (g : Roots r x y) : active r x := ⟨g.low,g.first.ge⟩
lemma Roots.right_ok (g : Roots r x y) : active r y := ⟨g.high,g.second.ge⟩

lemma Roots.strict (g : Roots r x y) (hr : floorLevel≤r) (hk : 1<k) :
    r<summit k ↔ x<k ∧ k<y := by
  refine ⟨?_,fun p => interior hr g.left_ok g.right_ok p.1 p.2⟩
  intro h
  constructor
  · rcases lt_trichotomy k x with ht|rfl|ht
    · exact (g.first.not_gt (interior hr ⟨hk,h.le⟩ g.right_ok ht g.gap)).elim
    · exact (g.first.not_gt h).elim
    exact ht
  rcases lt_trichotomy y k with ht|rfl|ht
  · exact (g.second.not_gt (interior hr g.left_ok ⟨hk,h.le⟩ g.gap ht)).elim
  · exact (g.second.not_gt h).elim
  exact ht

lemma Roots.closed (g : Roots r x y) (hr : floorLevel≤r) (hk : 1<k) :
    r≤summit k ↔ x≤k ∧ k≤y := by
  constructor
  · intro h
    constructor
    · exact le_of_not_gt (fun ht => g.first.not_gt (interior hr ⟨hk,h⟩ g.right_ok ht g.gap))
    exact le_of_not_gt (fun ht => g.second.not_gt (interior hr g.left_ok ⟨hk,h⟩ g.gap ht))
  rintro ⟨hu,hv⟩
  rcases hu.eq_or_lt with rfl|hu
  · exact g.first.ge
  rcases hv.eq_or_lt with rfl|hv
  · exact g.second.ge
  exact (interior hr g.left_ok g.right_ok hu hv).le

lemma Roots.nested (g : Roots r x y) (j : Roots s u v) (hr : floorLevel≤r)
    (he : r<s) : x<u ∧ v<y :=
  ⟨((g.strict hr j.low).mp (j.first.symm ▸ he)).1,
    ((g.strict hr j.high).mp (j.second.symm ▸ he)).2⟩

lemma Roots.unique (g : Roots r x y) (j : Roots r u v) (hr : floorLevel≤r) :
    x=u ∧ y=v :=
  ⟨le_antisymm ((g.closed hr j.low).mp j.first.ge).1 ((j.closed hr g.low).mp g.first.ge).1,
   le_antisymm ((j.closed hr g.high).mp g.second.ge).2 ((g.closed hr j.high).mp j.second.ge).2⟩

end MassBand
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
