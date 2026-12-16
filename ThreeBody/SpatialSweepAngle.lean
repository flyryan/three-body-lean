module

public import ThreeBody.SpatialSweepCompare

/-! # The physically measured squared cosine and its derivative -/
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
variable (j : Sight M e D f t d)

/-- The squared cosine between the line of the close pair and the
line from its center of mass to the third body. Fill the missing
pair direction at the collision with its limiting unit vector. -/
def cosineSq (_j : Sight M e D f t d) (s : ℝ) :=
  ⟪jacobi M f s,direction f t d s⟫^2/‖jacobi M f s‖^2

lemma cosine_sq_at : j.cosineSq t = j.cell.z^2 := by
  simp only [cosineSq,direction_here,cell,Sweep.cell,div_pow]

lemma cosine_sq_rate :
    HasDerivAt j.cosineSq (2*(j.cell.z*j.cell.v)) t := by
  have hx := (Ejection.spectator_diff j.law j.separate).hasDerivAt
  have hp := j.radius_pos
  have hd := ((hx.inner ℝ j.direction_rate).pow 2).div hx.norm_sq (pow_pos hp 2).ne'
  convert! hd using 1
  simp only [direction_here,inner_zero_right,zero_add,cell,Sweep.cell,Sweep.angular,
    Nat.cast_ofNat,Nat.reduceSub,pow_one,Pi.pow_apply]
  field_simp

lemma sweep_iff :
    j.cell.turn≠0 ↔ deriv j.cosineSq t≠0 := by
  rw [j.cosine_sq_rate.deriv,Sweep.Cell.turn,mul_assoc]
  simp [j.cell.ha.ne']

lemma high_iff : 0 ≤ j.cell.second ↔ 1/3 ≤ j.cosineSq t := by
  rw [cosine_sq_at,Sweep.Cell.second,mul_nonneg_iff_of_pos_left j.cell.ha]
  constructor <;> intro h <;> linarith

lemma spin_flat (H : MaximalFlight M P V D f) (hz : spinSquare M P V=0) :
    j.cell.turn=0 := by
  by_contra hh
  apply (j.cell_turn.mp hh).2
  have hr := j.radius_pos
  rw [j.spin_free H hz,Sweep.angular,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  field_simp
  ring

end Sight

end ThreeBody.Space.Tidal.LongRange.Impact
