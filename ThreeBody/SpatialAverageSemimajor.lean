module

public import ThreeBody.SpatialAverageCourse

/-! # Semimajor axis and velocity bounds valid for every chosen speed -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Average
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt)
open RadialPhase (Linear Repeats profile)
variable {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3}
  {x y w d W U A B C : E} {L v l h θ : ℝ}

open Shooting.Tilt (Chosen initial mass)
variable {p v : ℝ}
open Shooting.Tilt (axis base axis_norm base_norm)
variable (g : Chosen v k D f) (m : Match v f (mass.energyOf initial (Shooting.Tilt.velocity v k)) l θ W d)

include g in
lemma binding_bounds : 1/501 ≤ Shooting.Tilt.external ∧ Shooting.Tilt.external ≤ 2/498 := by
  have hs := g.separation le_rfl
  rw [g.run.position] at hs
  obtain ⟨hy,hw⟩ := le_min_iff.mp hs
  unfold Shooting.Tilt.external
  refine ⟨Shooting.Tilt.launch_cost,?_⟩
  have ha := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 498) hy
  have hb := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 498) hw
  linarith only [ha,hb]

include g m

lemma axis_bound : 495/1000 ≤ 2/l^2 ∧ 2/l^2 ≤ 502/1000 := by
  have he := m.energy
  rw [Shooting.Tilt.energy] at he
  obtain ⟨ha,hb⟩ := binding_bounds g
  obtain ⟨hc,hd⟩ := abs_le.mp (speed_norm g m).2
  have hk := sq_lt_sq' (abs_lt.mp g.small).1 (abs_lt.mp g.small).2
  have hl := sq_pos_of_pos m.root
  rw [le_div_iff₀ hl,div_le_iff₀ hl]
  constructor <;> linarith only [hc,hd,ha,hb,hk,sq_nonneg k,he]

lemma rescaled_direction : ‖v⁻¹ • W - axis‖ ≤ 1/140 := by
  have hv := zero_lt_one.trans_le g.fast
  rw [show v⁻¹ • W - axis = v⁻¹ • (W-v • axis) by rw [smul_sub,inv_smul_smul₀ hv.ne'],
    norm_smul_of_nonneg (inv_pos.mpr hv).le,inv_mul_le_iff₀ hv]
  have hc := course g m
  linarith only [hc,mul_le_mul_of_nonneg_right g.fast (norm_nonneg (W-v • axis)),g.fast]

lemma scaled_norm : 139/140 ≤ ‖v⁻¹ • W‖ ∧ ‖v⁻¹ • W‖ ≤ 141/140 := by
  have hh := (abs_norm_sub_norm_le (v⁻¹ • W) axis).trans (rescaled_direction g m)
  rw [axis_norm,abs_le] at hh
  constructor <;> linarith only [hh]

end Tidal.Average

end ThreeBody.Space
