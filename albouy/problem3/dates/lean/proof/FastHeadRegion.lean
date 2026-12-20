import FastGridFinal
import PlaneRatioFinal
import LevelRatioFinal

/-! The two families of admissible snapshot sets for simultaneous observations. -/
namespace Three.FastHead
noncomputable section
open Filter Topology Set RealPhase RealPhase.Data FastGrid MvPolynomial


structure Region (m : Data) (S : Set Snapshot) where
  window : FastFlow.Window m S
  valid : ∀ z ∈ S, m.Valid z
  prime : (equationsOf S).IsPrime
  clock : PoleTime.NoClock m S
  fixed : ∀ {g f : Phase}, g ∉ equationsOf S → LevelRatio.bracket m g f ∈ equationsOf S →
    ∃ a : ℝ, f - sc a * g ∈ equationsOf S

def spatial (m : Data) (h : ℝ) {L : V ℝ} (a : L ≠ 0) : Region m (m.shell h L) where
  window := FastFlow.spatial ⟨m,h,L⟩
  valid _ w := w.1
  prime := (m.shell_minimal h L).1.1
  clock := PoleTime.shell m h L
  fixed v := LevelRatio.constant a v

def planar (m : Data) (h : ℝ) {L l : V ℝ} (a : PlaneGap.compatible l L) :
    Region m (PlaneGap.slice m h L l) where
  window := FastFlow.planar ⟨m,h,L⟩ a
  valid _ w := w.1.1
  prime := (PlaneGap.properties m h a).2.2.2.2.1
  clock := PoleFlat.no_clock m h a
  fixed v := PlaneRatio.constant a v

end
end Three.FastHead
