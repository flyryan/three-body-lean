module

public import Rotor.Bodies

@[expose] public section
noncomputable section
namespace Rotor
open Set Filter Topology Tilt VelocityTriangle
open scoped Matrix
variable {ι : Type} {e : Fin 4 ≃ ι} {b : Bool} {m M : ι → ℝ}
  {q v : ℝ → Four.Row ι ℝ} {I : Set ℝ} {d f n X Y Z : V ℝ}
  {x y z r : Four.Row ι ℝ} {s t a w c h J : ℝ}

variable [Fintype ι]

lemma totals (e : Fin 4 ≃ ι) (hm : ∀ i,0 < m i) : 0 < ∑ i,m i := by
  rw [four_sum e]
  exact add_pos (add_pos (add_pos (hm _) (hm _)) (hm _)) (hm _)

lemma Axis.half (k : d ⬝ᵥ d = 1) (i : Axis e false d x) (j : Axis e false d y)
    (hm : ∀ i, 0 < m i) (B : m (e 2)=m (e 3)) :
    angular m x y = (2 * m (e 2) * area e d x y) • d := by
  rw [←translation (totals e hm).ne' (e 0),angular,i.rows.half_spin j.rows B,
    i.rows.half_position B,j.rows.half_position B,map_smul crossProduct,
    LinearMap.smul_apply,map_smul,cross_self,smul_zero,smul_zero,smul_zero,sub_zero,
    arm_cross k,smul_smul]

lemma mirror_moment (u l v r : ℝ) (d X Y : V ℝ) (z : 0 < u+l) :
    (2*l) • (X ⨯₃ Y) + (l*v) • (d ⨯₃ Y) + (l*r) • (X ⨯₃ d) -
    (u+u+l+l)⁻¹ • ((((u+l)*v) • d + (2*l) • X) ⨯₃ (((u+l)*r) • d + (2*l) • Y)) =
    (2*u*l/(u+l)) • (X ⨯₃ Y) := by
  have h : u+u+l+l ≠ 0 := by linarith
  refine (smul_right_injective (V ℝ) h) ?_
  dsimp only
  rw [smul_sub,smul_inv_smul₀ h,smul_smul,
    show (u+u+l+l)*(2*u*l/(u+l))=4*u*l by field_simp;ring]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,cross_self]
  module

lemma Axis.mirror (k : d ⬝ᵥ d = 1) (i : Axis e true d x) (j : Axis e true d y)
    (hm : ∀ i, 0 < m i) (A : m (e 0)=m (e 1)) (B : m (e 2)=m (e 3)) :
    angular m x y = (2 * m (e 0) * m (e 2) / (m (e 0)+m (e 2)) * area e d x y) • d := by
  rw [←translation (totals e hm).ne' (e 0),angular,i.rows.mirror_spin j.rows B,
    i.rows.mirror_position A B,j.rows.mirror_position A B,four_sum e m,←A,←B,
    mirror_moment _ _ _ _ _ _ _ (add_pos (hm _) (hm _)),arm_cross k,smul_smul]

theorem momentum (k : d ⬝ᵥ d = 1) (i : Axis e b d x) (j : Axis e b d y)
    (hm : ∀ i, 0 < m i) (B : m (e 2)=m (e 3)) (A : b = true → m (e 0)=m (e 1)) :
    angular m x y = (inertia m e b * area e d x y) • d := by
  cases b
  · exact i.half k j hm B
  · exact i.mirror k j hm (A rfl) B

end Rotor
