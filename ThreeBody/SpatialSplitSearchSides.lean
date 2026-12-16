module

public import ThreeBody.SpatialSplitSearchProfile

/-! # The answers on each side are monotone going outward -/
@[expose] public section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
namespace SplitSearch
open Rarity.Arc Rarity.MassBand Rarity.MassProbe
variable {q b c s t k r u v G x y e : ℝ} {N n i j : ℕ} {M : Masses}
variable {a d f w h z l o p : ℝ}
variable {m D X R : ℝ}
variable {L H P U A B J : ℕ}

open Transfer (part part_mono)
variable {F : ℕ → Bool}

def leftTest (F : ℕ → Bool) (n i : ℕ) := F (pivot n-1-i)
def rightTest (F : ℕ → Bool) (n i : ℕ) := F (pivot n+1+i)

lemma Profile.left (g : Profile F n X) (h : Optimal D X) (hn : 2≤n) :
    Desc (leftTest F n) 0 (pivot n-1) := by
  intro i j _ hij hj he
  unfold leftTest at he ⊢
  have hp := (pivot_range hn).2
  rcases g with f|⟨s,t,_,ht,f⟩
  · exact (f _ (by omega) (by omega) he).elim
  have hu := (f (pivot n-1-j) (by omega) (by omega)).mp he
  apply (f _ (by omega) (by omega)).mpr
  exact ⟨hu.1.trans (part_mono _ (by omega)),(west h hn (by omega)).le.trans ht⟩

lemma Profile.right (g : Profile F n X) (h : Optimal D X) (hn : 2≤n) (hd : n≤10^60) :
    Desc (rightTest F n) 0 (n/2-pivot n) := by
  intro i j _ hij hj he
  unfold rightTest at he ⊢
  have hp := (pivot_range hn).1
  rcases g with f|⟨s,t,hs,_,f⟩
  · exact (f _ (by omega) (by omega) he).elim
  have hu := (f (pivot n+1+j) (by omega) (by omega)).mp he
  apply (f _ (by omega) (by omega)).mpr
  refine ⟨hs.trans (east h hn hd ?_ ?_).le,(part_mono _ ?_).trans hu.2⟩ <;> omega

lemma Profile.middle (g : Profile F n X) (hi : 0 < i) (hl : i≤L) (hr : L≤H)
    (hu : H≤n/2) (ha : F i=true) (hb : F H=true) : F L=true := by
  rcases g with f|⟨s,t,_,_,f⟩
  · exact (f i hi (by omega) ha).elim
  have ha' := (f i hi (by omega)).mp ha
  have hb' := (f H (by omega) hu).mp hb
  exact (f L (by omega) (by omega)).mpr
    ⟨ha'.1.trans (part_mono _ hl),(part_mono _ hr).trans hb'.2⟩

end SplitSearch
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
