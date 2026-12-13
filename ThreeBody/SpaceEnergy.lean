module

public import ThreeBody.SpaceGradient

/-! # The common momentum shift preserves the extended energy -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

variable {M : Masses} {p : Phase} {e a t k : ℝ} {z : ℝ → Phase}

lemma edgeRate_eq (A h : ℝ) (D : E) (u w x y : U) :
    edgeRate A h D u w x y = ⟪y,X h D u w⟫ - ⟪x,Y A D u w⟫ := by
  simp only [edgeRate,db,B,X,Y,L_comm x w,inner_add_left,inner_add_right,
    inner_sub_right,real_inner_smul_left,real_inner_smul_right,adjoint]
  rw [real_inner_comm u x,real_inner_comm w y]
  ring

lemma shift_rate (A h k : ℝ) (D d : E) (u w : U) :
    edgeRate A h D u w (k • X h D u w) (k • (Y A D u w - (2:ℝ) • Lt u d)) =
      -(2*k) * ⟪L u (X h D u w),d⟫ := by
  rw [edgeRate_eq,real_inner_smul_left,inner_sub_left,real_inner_smul_left,
    real_inner_smul_left,adjoint,real_inner_comm (X h D u w) (Y A D u w),
    real_inner_comm (X h D u w) (Lt u d)]
  ring

theorem dK_field (M : Masses) (e k : ℝ) (p : Phase) :
    dK M e p (k • field M e p) = 0 := by
  simp only [dK,field,Prod.smul_fst,Prod.smul_snd,X₁,X₂,X₃,Y₁,Y₂,Y₃,shift_rate]
  have hh := congrArg (fun v : E => ⟪v,delta M e p⟫) (total_X M p)
  simp only [real_inner_smul_left,inner_add_left,inner_zero_left,X₁,X₂,X₃] at hh
  linear_combination -k * hh

theorem K_deriv (_hp : 0 < R (z t)) (hz : HasDerivAt z (k • field M e (z t)) t) :
    HasDerivAt (fun s => K M e (z s)) 0 t := by
  have h := K_rate M e hz
  rw [dK_field] at h
  exact h

end ThreeBody.Space
