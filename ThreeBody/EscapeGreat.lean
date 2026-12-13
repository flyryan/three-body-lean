module

public import ThreeBody.EscapeCoordinates
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-! # Exact closest angle to the fixed isosceles great circle -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Escape

open scoped RealInnerProductSpace
variable {x y : ℂ} {p q : Space3} {δ ε : ℝ}

def planar (p : Space3) : Space3 := !₂[p 0,0,p 2]

lemma planar_norm (hp : ‖p‖ = 1) : ‖planar p‖^2 = 1 - p 1^2 := by
  have hh := norm3 p
  rw [hp,one_pow] at hh
  rw [norm3]
  change p 0^2 + (0:ℝ)^2 + p 2^2 = 1 - p 1^2
  linarith only [hh]

lemma planar_dot (p : Space3) (hq : q ∈ circle) : ⟪p,q⟫ = ⟪planar p,q⟫ := by
  rw [dot3,dot3,hq.2]
  change p 0*q 0 + p 1*0 + p 2*q 2 = p 0*q 0 + 0*0 + p 2*q 2
  ring

lemma planar_max (p : Space3) (hq : q ∈ circle) : ⟪p,q⟫ ≤ ‖planar p‖ := by
  rw [planar_dot p hq]
  have h := abs_real_inner_le_norm (planar p) q
  rw [hq.1,mul_one] at h
  exact (le_abs_self _).trans h

lemma planar_attain (p : Space3) : ∃ q ∈ circle, ⟪p,q⟫ = ‖planar p‖ := by
  rcases eq_or_lt_of_le (norm_nonneg (planar p)) with he|hp
  · let q : Space3 := !₂[1,0,0]
    have hq : q ∈ circle := by
      refine ⟨(sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_,rfl⟩
      rw [norm3]
      change (1:ℝ)^2 + 0^2 + 0^2 = 1^2
      norm_num
    refine ⟨q,hq,?_⟩
    rw [planar_dot p hq,norm_eq_zero.mp he.symm,inner_zero_left,norm_zero]
  · let q := ‖planar p‖⁻¹ • planar p
    have hq : q ∈ circle := by
      constructor
      · unfold q
        rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,
          inv_mul_cancel₀ hp.ne']
      · change ‖planar p‖⁻¹ * 0 = 0
        exact mul_zero _
    refine ⟨q,hq,?_⟩
    rw [planar_dot p hq]
    unfold q
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
    field_simp

lemma planar_angle (hp : ‖p‖ = 1) : arccos ‖planar p‖ = arcsin |p 1| := by
  rw [arccos_eq_arcsin (norm_nonneg _),planar_norm hp,sub_sub_cancel,sqrt_sq_eq_abs]

/-- The minimum is attained even at either pole of the circle. -/
theorem closest_angle (hp : ‖p‖ = 1) :
    IsLeast ((InnerProductGeometry.angle p) '' circle) (arcsin |p 1|) := by
  rw [← planar_angle hp]
  constructor
  · obtain ⟨q,hq,he⟩ := planar_attain p
    exact ⟨q,hq,by rw [InnerProductGeometry.angle,hp,hq.1,he,one_mul,div_one]⟩
  · rintro _ ⟨q,hq,rfl⟩
    rw [InnerProductGeometry.angle,hp,hq.1,one_mul,div_one]
    exact arccos_le_arccos (planar_max p hq)

end ThreeBody.Release.Escape
