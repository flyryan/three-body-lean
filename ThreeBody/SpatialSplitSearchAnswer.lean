module

public import ThreeBody.SpatialSplitSearchFind

/-! # Joining both monotone searches without leaving a gap at the pivot -/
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

variable {F : ℕ → Bool} {a b : Run}

lemma Pair.gap (g : Pair F n a b) (h : Profile F n X) (hh : F (pivot n)≠true) :
    a.stop=0 ∨ b.stop=0 := by
  have hl := g.left.upper
  have hr := g.right.upper
  have hp := pivot_range g.enough
  by_contra! he
  have hu : 0<pivot n-1 := by omega
  have hv : pivot n+1≤n/2 := by omega
  have hw := (g.western hu (by omega)).mpr (by omega)
  have hz := (g.eastern (by omega) hv).mpr (by omega)
  exact hh (h.middle hu (by omega) (by omega) hv hw hz)

lemma Pair.bounds (g : Pair F n a b) :
    let result := combine (pivot n) (F (pivot n)) a b
    1≤result.first ∧ result.first+result.count≤n/2+1 := by
  have hl := g.left.upper
  have hr := g.right.upper
  have hp := pivot_range g.enough
  cases F (pivot n)
  · simp only [combine,Bool.false_or,decide_eq_true_eq,Bool.false_eq_true,ite_false]
    split_ifs <;> omega
  simp only [combine,Bool.true_or,ite_true]
  omega

lemma Pair.correct (g : Pair F n a b) (h : Profile F n X) (hl : 0<j) (hu : j≤n/2) :
    let result := combine (pivot n) (F (pivot n)) a b
    F j=true ↔ result.first≤ j ∧ j<result.first+result.count := by
  have hw := g.left.upper
  have hv := g.right.upper
  have hp := pivot_range g.enough
  cases hc : F (pivot n)
  · have he := g.gap h (by simp [hc])
    simp only [combine,Bool.false_or,decide_eq_true_eq,Bool.false_eq_true,ite_false]
    rcases lt_trichotomy j (pivot n) with hj|hj|hj
    · rw [g.western hl hj]
      split_ifs <;> omega
    · rw [hj,hc]
      simp only [Bool.false_eq_true,false_iff]
      split_ifs <;> omega
    rw [g.eastern hj hu]
    split_ifs <;> omega
  simp only [combine,Bool.true_or,ite_true]
  rcases lt_trichotomy j (pivot n) with hj|hj|hj
  · rw [g.western hl hj]
    omega
  · rw [hj,hc]
    simp only [true_iff]
    omega
  rw [g.eastern hj hu]
  omega

end SplitSearch
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
