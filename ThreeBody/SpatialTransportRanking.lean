module

public import ThreeBody.SpatialTransportPhysical
public import ThreeBody.SpatialFamilyDiameter

/-! # Closest pair and counts for the entire input family -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Newton.Family
open Enclosures.TestFlight (problem)
variable {M : Masses} {Q V X Y : Triple3} {D : Set ℝ} {F : ℝ → Triple3}
  {a r : ℝ} {ε δ : ℚ}

open Extended
variable {s : Study} {b : Box} {gs : List Transport.Bundle}
  {M' : Masses} {f : ℝ → Triple3} {ac bc : ℕ} {j : Fin s.job.marks.length}

structure Breakdown (s : Study) (j : Fin s.job.marks.length) (ac bc : ℕ) : Prop where
  ab : ∀ i, (s.job.marks.get i).label ≠ .ab
  counts : Expected s.job.marks ac bc
  winner : Wins s.job.marks j
  pair : (s.job.marks.get j).label = .bc

/-- A single history records the labels, times and distances. The winning
pair and time are strictly better than every other pair or time. -/
structure Ranked (s : Study) (j : Fin s.job.marks.length) (ac bc : ℕ)
    (b : Box) (M : Masses) (Q V : Triple3) (F : ℝ → Triple3) : Prop
    extends Solution s b M Q V F where
  best : ∃ a u d, Surface.Profile F 0 s.job.stop s.job.marks s.job.brackets a u d ∧
    ClosestOn F 0 s.job.stop .bc (u j)
  clear : ∀ t ∈ Icc 0 (s.job.stop:ℝ), 3/5 < distance F .ab t
  numbers : Totals F s.job.stop ac bc

theorem Solution.ranked (h : Solution s b M Q V F) (he : 0 ≤ s.job.stop)
    (z : Breakdown s j ac bc) : Ranked s j ac bc b M Q V F := by
  obtain ⟨a,u,d,hp⟩ := h.timeline
  have hb := boundary (by exact_mod_cast he) hp
  have hw := closestOn hp.toEpisodes hb.1 hb.2 z.winner
  rw [z.pair] at hw
  have ha : ∀ t ∈ Icc (0:ℝ) s.job.stop, 3/5 < distance F .ab t := by
    intro t ht
    rcases lt_trichotomy (distance F .ab t) (3/5) with l|l|l
    · obtain ⟨i,hi,_⟩ := (hp.inside t ht .ab).mp l
      exact (z.ab i hi.symm).elim
    · obtain ⟨i,hi,_⟩ := (hp.equal t ht .ab).mp l
      exact (z.ab i hi.symm).elim
    exact l
  have hv := hp.toEnumeration
  exact ⟨h,⟨a,u,d,hp,hw⟩,ha,fun t ht => (ha t ht).le,
    (pair_count hv .ac).trans z.counts.2.1,(pair_count hv .bc).trans z.counts.2.2⟩

theorem Study.ranked (hc : s.test gs = some b) (he : 0 ≤ s.job.stop)
    (z : Breakdown s j ac bc) (h : Cube (s.job.radius:ℝ) M Q V) :
    ∃! F, Ranked s j ac bc b M Q V F := by
  obtain ⟨f,hf,hu⟩ := Study.uniform hc h
  exact ⟨f,hf.ranked he z,fun g hg => hu g hg.toSolution⟩

theorem Solution.spread (h : Solution s b M Q V F) (k : Solution s b M' X Y f) :
    ‖F s.job.stop - f s.job.stop‖ < 2 * (s.position:ℝ) ∧
    ‖deriv F s.job.stop - deriv f s.job.stop‖ < 2 * (s.job.tolerance:ℝ) := by
  refine ⟨?_,(h.toOutcome.diameter k.toOutcome).2⟩
  rw [two_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Search.realize b.q) _).trans_lt ?_
  rw [norm_sub_rev (Search.realize b.q)]
  exact add_lt_add h.sharp.2.1 k.sharp.2.1

end Newton.Family

end ThreeBody.Space
