module

public import ThreeBody.SpatialFamilyDiameter

/-! # Uniform timing and distance stability for all 27 encounters -/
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

/- These widths are proved directly from the 27 rational reports. -/
set_option maxHeartbeats 4000000 in
theorem precision49 : ∀ i : Fin 27,
    (clock49 i).b - (clock49 i).a = 2/10^34 ∧
    (twentySeven.get i).right - (twentySeven.get i).left = 2/10^34 ∧
    (clock49 i).d - (clock49 i).c = 2/10^34 ∧
    (twentySeven.get i).upper - (twentySeven.get i).lower = 2/10^30 := by
  decide +kernel

variable {f : ℝ → Triple3} {a₁ u₁ d₁ a₂ u₂ d₂ : Fin 27 → ℝ}

theorem visits_diameter
    (h : Surface.Profile F 0 49 twentySeven clock49 a₁ u₁ d₁)
    (k : Surface.Profile f 0 49 twentySeven clock49 a₂ u₂ d₂) (i : Fin 27) :
    |a₁ i - a₂ i| < 2/10^34 ∧ |u₁ i - u₂ i| < 2/10^34 ∧
    |d₁ i - d₂ i| < 2/10^34 ∧
    |distance F (twentySeven.get i).label (u₁ i) -
      distance f (twentySeven.get i).label (u₂ i)| < 2/10^30 := by
  obtain ⟨ha,hu,hd,hp⟩ := precision49 i
  have ha' := span (h.entries i) (k.entries i)
  have hu' := span (h.bounds i).1 (k.bounds i).1
  have hd' := span (h.exits i) (k.exits i)
  have hp' := span (h.bounds i).2 (k.bounds i).2
  rw [ha] at ha'
  rw [hu] at hu'
  rw [hd] at hd'
  rw [hp] at hp'
  push_cast at ha' hu' hd' hp'
  exact ⟨ha',hu',hd',hp'⟩

end Newton.Family

end ThreeBody.Space
