module

public import ThreeBody.SpatialFamilySeven

/-! # A continuous interval of common launch multipliers -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Newton.Family
open Enclosures.TestFlight (problem)
variable {M : Masses} {Q V X Y : Triple3} {D : Set ℝ} {F : ℝ → Triple3}
  {a r : ℝ} {ε δ : ℚ}

variable {b : Box} {gs : List Panel}

/-- A common rescaling changes the largest velocity component by
exactly one five-hundredth of the change in the multiplier. -/
theorem rescale_iff (l r : ℝ) :
    Cube r Seven.masses Seven.initial (Seven.velocities l) ↔ |l-1| ≤ 500*r := by
  constructor
  · intro h
    have hv := (h.data.velocity 2).2.1
    norm_num [Seven.velocities,Seven.vector] at hv
    rw [abs_le] at hv ⊢
    constructor <;> linarith
  intro h
  have hr : 0 ≤ r := by linarith [abs_nonneg (l-1)]
  rw [abs_le] at h
  refine ⟨⟨Box9.refl hr _,?_⟩,Parameters.fixed hr⟩
  intro i
  fin_cases i <;> norm_num [Seven.velocities,Seven.vector,abs_le] <;>
    repeat' first | constructor | linarith

theorem multipliers12 (hc : checkBox box12 gs = some b)
    (hl : |a-1| ≤ 500*(1/2^256)) :
    ∃! F, Stable12 b Seven.masses Seven.initial (Seven.velocities a) F :=
  through12 hc ((rescale_iff a _).mpr hl)

theorem multipliers49 (hc : checkBox box49 gs = some b)
    (hl : |a-1| ≤ 500*(1/2^736)) :
    ∃! F, Stable b Seven.masses Seven.initial (Seven.velocities a) F :=
  through49 hc ((rescale_iff a _).mpr hl)

end Newton.Family

end ThreeBody.Space
