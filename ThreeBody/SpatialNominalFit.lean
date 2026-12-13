module

public import ThreeBody.SpatialNominalRadius
public import ThreeBody.SevenCount

/-! # Every narrow bracket uses less than one sixth of the allowance -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Newton.Nominal

def pairNumber : Pair → Seven.Pair
  | .ab => (0,1)
  | .bc => (1,2)
  | .ac => (0,2)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem matches_table : ∀ i, pairNumber (proposed i).label = (Seven.data i).pair ∧
    fits (Seven.data i).time (proposed i).left (proposed i).right = true ∧
    fits (Seven.data i).distance (proposed i).lower (proposed i).upper = true := by
  decide +kernel

variable {F : ℝ → Triple3} {τ : Fin 7 → ℝ}

noncomputable def readings (F : ℝ → Triple3) (τ : Fin 7 → ℝ) : Fin 7 → ℝ :=
  fun i => distance F (proposed i).label (τ i)

def Tight (F : ℝ → Triple3) (τ : Fin 7 → ℝ) :=
  ∀ i, |τ i-(Seven.data i).time.center (1/2)| < (Seven.data i).time.width / 6 ∧
    |readings F τ i-(Seven.data i).distance.center (1/2)| < (Seven.data i).distance.width / 6

theorem tight (h : ∀ i, (proposed i).Contains F (τ i)) : Tight F τ :=
  fun i => ⟨sixth (matches_table i).2.1 (h i).1,sixth (matches_table i).2.2 (h i).2⟩

theorem Tight.within (h : Tight F τ) : Seven.Within (1/2) τ (readings F τ) :=
  fun i => ⟨enclosed (h i).1, enclosed (h i).2⟩

end Newton.Nominal

end ThreeBody.Space
