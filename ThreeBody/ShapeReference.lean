module

public import ThreeBody.ShapeLock

/-! # Equilateral reference triangles in the given ambient space -/
@[expose] public section
noncomputable section
open Set Real
open scoped RealInnerProductSpace
namespace ThreeBody
open Variational (independent)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma Variational.independent.perp {x y : E} (h : independent x y) :
    0 < ‖x‖ ∧ ∃ z : E, 0 < ‖z‖ ∧ ⟪x,z⟫ = 0 := by
  have hx : 0 < ‖x‖ := norm_pos_iff.mpr (by intro he; simp [independent,he] at h)
  let z := ‖x‖^2 • y - ⟪x,y⟫ • x
  refine ⟨hx,z,norm_pos_iff.mpr ?_,?_⟩
  · intro hz
    have he : ⟪y,z⟫ = 0 := by rw [hz,inner_zero_right]
    simp only [z,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
      real_inner_comm x y] at he
    unfold independent at h
    linarith only [he,h]
  simp only [z,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  ring

theorem triangle.equilateral_exists {Q : Bodies E} (hq : triangle Q) :
    ∃ Z : Bodies E, triangle Z ∧ Uniform.equilateral Z := by
  let x := leftGap Q
  have hp : independent x (rightGap Q) := hq
  obtain ⟨hx,z,hz,ho⟩ := hp.perp
  let c := √3*‖x‖/(2*‖z‖)
  have hc : c^2*‖z‖^2 = 3*‖x‖^2/4 := by
    unfold c
    rw [div_pow,mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    field_simp
    ring
  let w := (1/2:ℝ) • x + c • z
  have hw : ‖w‖^2 = ‖x‖^2 := by
    simp only [w,norm_add_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
      real_inner_smul_left,real_inner_smul_right,ho]
    linarith only [hc]
  have ha : ⟪x,w-x⟫ = -(‖x‖^2)/2 := by
    simp only [w,inner_sub_right,inner_add_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,ho]
    ring
  have hb : ‖w-x‖^2 = ‖x‖^2 := by
    rw [norm_sub_sq_real,hw,real_inner_comm x w]
    rw [inner_sub_right,real_inner_self_eq_norm_sq] at ha
    linarith only [ha]
  refine ⟨(0,x,w),?_,?_⟩
  · simp only [triangle,independent,leftGap,rightGap,sub_zero,ha,hb]
    linarith only [pow_pos hx 4]
  simp only [Uniform.equilateral,Uniform.d12,Uniform.d23,Uniform.d13,sub_zero,hb,hw,and_self]

theorem Sundman.best {M : Masses} {F : Gaps} (hf : M.Represents F)
    {Q : Bodies E} (hq : triangle Q) (he : Uniform.equilateral Q) :
    BestShape F.frame (F.project Q).1 (F.project Q).2 := by
  have hr := ordinary_triangle M hq
  have hh := at_equilateral M hr he
  rw [M.binding_eq hf,M.spread_eq hf] at hh
  refine ⟨((F.triangle_iff Q).mpr hq).size,regular_columns F hr,fun _ _ h => ?_⟩
  rw [← hh]
  exact frame_minimum M hf h

end ThreeBody
