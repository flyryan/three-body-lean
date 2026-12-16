module

public import ThreeBody.SpatialSweepScanner

/-! # Why the six inputs measure the angle condition at every binary -/
@[expose] public section
noncomputable section
open ThreeBody.Release
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact

open BoundedPair (Outcome)
open Inertia

variable {M N : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {t s a b c r : ℝ} {n : ℕ}

open Congruence
open Ejection.Cycle (labels masses)
variable {p : ℝ → ℝ} {u : ℝ}
open scoped RealInnerProductSpace
open Ejection (jacobi)
open Flyout (outerMass outer_pos)
open BoundedPair (lengthAt)
variable {x y d A B w : E} {e ι : ℝ}
open Flyout (innerMass left right)
open BoundedPair (binding)
open Axial
open Multipole
variable {v z : ℝ}

variable {q L U K₀ T ξ θ α β γ R S : ℝ} {C : Masses}


namespace Sight
open RadialPhase (instant)
open Sweep (readings)

variable (j : Sight M e D f t d)
include j

lemma energy_scale {ℓ : ℝ} (hl : 0 < ℓ) :
    let R := ‖jacobi M f t‖
    let I := outerMass M*R^2
    e=5*(innerMass M*ℓ^2)*(9*instant M e f t/(5*ℓ^2))/9+
      I*(‖deriv (jacobi M f) t‖^2/R^2)/2-I*(M.G*M.total/R^3) := by
  dsimp only
  have ha : 5*(innerMass M*ℓ^2)*(9*instant M e f t/(5*ℓ^2))/9 =
      innerMass M*instant M e f t := by field_simp
  rw [ha,Site.inner_energy,j.exterior_at,Detection.gravity]
  have hr := j.radius_pos
  field_simp
  ring

lemma spin_scale (H : MaximalFlight M P V D f) :
    let R := ‖jacobi M f t‖
    let I := outerMass M*R^2
    spinSquare M P V=I^2*(‖deriv (jacobi M f) t‖^2/R^2)-
      (I*(⟪jacobi M f t,deriv (jacobi M f) t⟫/R^2))^2 := by
  dsimp only
  have hs := j.speed_id H
  rw [j.inertia,j.expansion] at hs
  have hr := j.radius_pos
  rw [eq_sub_iff_add_eq'.mpr hs.symm]
  field_simp

theorem scanner (H : MaximalFlight M P V D f) :
    let J := readings (inertiaAt M f) t
    let a := Sweep.signed J e (spinSquare M P V)
    Sweep.moment J a=j.cell.second ∧ Sweep.change J a=j.cell.turn := by
  obtain ⟨ℓ,hℓ,he⟩ := positive_cube (show 0<9*gm M/2 by have := gm_pos M; positivity)
  have hr := ContactSeries.physical j he H (regular_launch H)
  exact (Sweep.scan hr (mul_pos (outer_pos M) (pow_pos j.radius_pos _))
    (mul_pos (Flyout.inner_pos M) (pow_pos hℓ _)) (j.energy_scale hℓ) (j.spin_scale H)).2

end Sight

end ThreeBody.Space.Tidal.LongRange.Impact
