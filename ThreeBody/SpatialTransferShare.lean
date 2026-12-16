module

public import ThreeBody.SpaceRarityUniform

/-! # A range of unequal shares without orders 19 and 20 -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
namespace Transfer
open Rarity.Arc
variable {q b c s t k r u v G x y e : ℝ} {N n i j : ℕ} {M : Masses}

def Room (s : ℝ) := s∈Ioo (42/100:ℝ) (1/2)
def edge (s : ℝ) := onset (parameter s (1-s))

lemma Room.pos (hs : Room s) : 0<s := lt_trans (by norm_num) hs.1
lemma Room.other (hs : Room s) : 0<1-s := by linarith only [hs.2]
lemma Room.ordered (hs : Room s) : s<1-s := by linarith only [hs.2]

lemma inside (hk : 11<k) : Room (toShare k) := by
  have he : 1<k := by linarith only [hk]
  exact ⟨share_left he (by norm_num) (by linarith only [hk]),share_half he⟩

lemma back (hk : 11<k) : parameter (toShare k) (1-toShare k)=k := by
  have hh := (inside hk).ordered
  have he := share_square (show 1<k by linarith only [hk])
  have ht := sub_ne_zero.mpr hh.ne
  unfold parameter
  field_simp
  linarith only [he]

lemma edge_cont (hs : Room s) : ContinuousAt edge s := by
  have hc : ContinuousAt (fun u : ℝ => (u,1-u)) s := by fun_prop
  exact (pair_cont hs.pos hs.other hs.ordered.ne).comp (f:=fun u : ℝ => (u,1-u)) hc

lemma none_here (hs : Room s) : ListAt (parameter s (1-s)) ∅ ∅ := by
  obtain ⟨x,y,h⟩ := splits
  apply h.none hs.pos hs.other
  rw [lighter,min_eq_left hs.ordered.le,add_sub_cancel,div_one]
  linarith only [hs.1,h.second.2]

lemma two_points (h : Best k) (hq : onset k<q) :
    ∃ s t, Room s ∧ Room t ∧ s<t ∧ edge s<q ∧ q<edge t := by
  obtain ⟨j,hj,hl⟩ := ((eventually_gt_atTop k).and
    (onset_unbounded.eventually (eventually_gt_atTop q))).exists
  have hu := h.high.trans hj
  refine ⟨_,_,inside h.high,inside hu,share_strict h.curve hj,?_,?_⟩
  · rwa [edge,back h.high]
  rwa [edge,back hu]

end Transfer
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
