module

public import ThreeBody.SpatialSplitSearchUnits

/-! # The reported integer interval and its cardinality coincide with the physical set -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
namespace SplitSearch
open Rarity.Arc Rarity.MassBand Rarity.MassProbe
variable {q b c s t k r u v G x y e : ℝ} {N n i j : ℕ} {M : Masses}
variable {a d f w h z l o p : ℝ}
variable {m D X R : ℝ}
variable {L H P U A B J : ℕ}

variable {α : ℚ}

def interval (a : Result) := Finset.Ico a.first (a.first+a.count)

lemma interval_card (a : Result) : (interval a).card=a.count := by
  rw [interval,Nat.card_Ico,Nat.add_sub_cancel_left]

lemma physical_range (h : Possible G q w n j) : 0<j ∧ j≤n/2 := by
  obtain ⟨hj,M,_,_,h₂,_⟩ := h
  refine ⟨?_,by omega⟩
  by_contra! hn
  have ht := M.h₂
  rw [h₂,show j=0 by omega] at ht
  norm_num at ht

/-- Every unordered positive split appears once. A query consists of evaluating
the least-order algorithm at the heavy mass and one proposed integer split. -/
theorem exact_set (hn : 2≤n) (hd : n≤10^60) (ha : (n:ℝ)≤α)
    (hu : (α:ℝ)/n≤MassBand.cap) (hg : 0<G) (hw : 0<w) :
    choices G ((α:ℝ)/n) w n = interval (solve α n) := by
  classical
  obtain ⟨D,X,h⟩ := optimum
  have g := profile h hn ha hu
  have a := runs g h hn hd
  have hl : 1≤(solve α n).first ∧
      (solve α n).first+(solve α n).count≤n/2+1 := a.bounds
  ext j
  rw [choices,Finset.mem_filter,Finset.mem_range,interval,Finset.mem_Ico]
  constructor
  · rintro ⟨_,hj⟩
    obtain ⟨hx,hy⟩ := physical_range hj
    exact (a.correct g hx hy).mp ((equivalent hn ha hg hw hx hy).mp hj)
  intro hj
  have hx : 0<j := by omega
  have hy : j≤n/2 := by omega
  exact ⟨by omega,(equivalent hn ha hg hw hx hy).mpr ((a.correct g hx hy).mpr hj)⟩

theorem exact_count (hn : 2≤n) (hd : n≤10^60) (ha : (n:ℝ)≤α)
    (hu : (α:ℝ)/n≤MassBand.cap) (hg : 0<G) (hw : 0<w) :
    (choices G ((α:ℝ)/n) w n).card = (solve α n).count := by
  rw [exact_set hn hd ha hu hg hw,interval_card]

theorem calls (hn : 2≤n) (hd : n≤10^60) (ha : (n:ℝ)≤α)
    (hu : (α:ℝ)/n≤MassBand.cap) :
    Budget n (solve α n).trace := by
  obtain ⟨D,X,h⟩ := optimum
  exact budget (profile h hn ha hu) h hn hd

end SplitSearch
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
