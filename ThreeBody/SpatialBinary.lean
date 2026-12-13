module

public import ThreeBody.SpatialSpectator

/-! # Two-sided directions and the motion of the third body in physical time -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Run
variable (H : Run M e z)
include H

theorem direction₁ (hz : r₁ (z t) = 0) :
    Tendsto (fun u => unitEdge ((orbit M e z u).2.1 - (orbit M e z u).1))
      (𝓝[≠] (clock M e z t)) (𝓝 (ray (z t).2.1)) := by
  apply H.read_limit (H.ray₁_limit hz)
  intro s
  rw [H.point]

theorem spectator₁ (hz : r₁ (z t) = 0) :
    HasDerivAt (fun u => (orbit M e z u).2.2) (vel M (z t)).2.2 (clock M e z t) ∧
    HasDerivAt (fun u => (speed M e z u).2.2) (M.accel (pos M (z t))).2.2 (clock M e z t) := by
  obtain ⟨_,ha,hb,_⟩ := (H.valid t).binary₁ (H.full t).1 hz
  apply H.spectator (i := fun q => q.2.2) (fun _ _ _ h => h.snd.snd)
    (by fun_prop) (vel₃_continuous M ha hb)
  obtain ⟨n₁,n₂,n₃⟩ := gap_norms (H.valid t)
  have h₁ := Release.pull_smooth (g := fun q : Bodies E => q.2.2-q.2.1)
    (Q := pos M (z t)) (by fun_prop) (by rw [n₂]; exact ha)
  have h₂ := Release.pull_smooth (g := fun q : Bodies E => q.2.2-q.1)
    (Q := pos M (z t)) (by fun_prop) (by rw [n₃]; exact hb)
  apply ContDiffAt.continuousAt (𝕜 := ℝ) (n := 1)
  simp only [Masses.accel]
  fun_prop

theorem direction₂ (hz : r₂ (z t) = 0) :
    Tendsto (fun u => unitEdge ((orbit M e z u).2.2 - (orbit M e z u).2.1))
      (𝓝[≠] (clock M e z t)) (𝓝 (ray (z t).2.2.1)) := by
  apply H.read_limit (H.ray₂_limit hz)
  intro s
  rw [H.point]

theorem spectator₂ (hz : r₂ (z t) = 0) :
    HasDerivAt (fun u => (orbit M e z u).1) (vel M (z t)).1 (clock M e z t) ∧
    HasDerivAt (fun u => (speed M e z u).1) (M.accel (pos M (z t))).1 (clock M e z t) := by
  obtain ⟨_,ha,hb,_⟩ := (H.valid t).binary₂ (H.full t).1 hz
  apply H.spectator (i := fun q => q.1) (fun _ _ _ h => h.fst)
    (by fun_prop) (vel₁_continuous M ha hb)
  obtain ⟨n₁,n₂,n₃⟩ := gap_norms (H.valid t)
  have h₁ := Release.pull_smooth (g := fun q : Bodies E => q.2.2-q.1)
    (Q := pos M (z t)) (by fun_prop) (by rw [n₃]; exact ha)
  have h₂ := Release.pull_smooth (g := fun q : Bodies E => q.2.1-q.1)
    (Q := pos M (z t)) (by fun_prop) (by rw [n₁]; exact hb)
  apply ContDiffAt.continuousAt (𝕜 := ℝ) (n := 1)
  simp only [Masses.accel]
  fun_prop

theorem direction₃ (hz : r₃ (z t) = 0) :
    Tendsto (fun u => unitEdge ((orbit M e z u).1 - (orbit M e z u).2.2))
      (𝓝[≠] (clock M e z t)) (𝓝 (ray (z t).2.2.2)) := by
  apply H.read_limit (H.ray₃_limit hz)
  intro s
  rw [H.point]

theorem spectator₃ (hz : r₃ (z t) = 0) :
    HasDerivAt (fun u => (orbit M e z u).2.1) (vel M (z t)).2.1 (clock M e z t) ∧
    HasDerivAt (fun u => (speed M e z u).2.1) (M.accel (pos M (z t))).2.1 (clock M e z t) := by
  obtain ⟨_,ha,hb,_⟩ := (H.valid t).binary₃ (H.full t).1 hz
  apply H.spectator (i := fun q => q.2.1) (fun _ _ _ h => h.snd.fst)
    (by fun_prop) (vel₂_continuous M ha hb)
  obtain ⟨n₁,n₂,n₃⟩ := gap_norms (H.valid t)
  have h₁ := Release.pull_smooth (g := fun q : Bodies E => q.2.1-q.1)
    (Q := pos M (z t)) (by fun_prop) (by rw [n₁]; exact ha)
  have h₂ := Release.pull_smooth (g := fun q : Bodies E => q.2.2-q.2.1)
    (Q := pos M (z t)) (by fun_prop) (by rw [n₂]; exact hb)
  apply ContDiffAt.continuousAt (𝕜 := ℝ) (n := 1)
  simp only [Masses.accel]
  fun_prop

end Run

end ThreeBody.Space
