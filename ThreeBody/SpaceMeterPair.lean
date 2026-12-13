module

public import ThreeBody.SpaceMeterIndex

/-! # An edgewise pairing recovers the gravitational contribution without division -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Meter
variable {M : Masses} {e b s t x y a P L : ℝ} {z : ℝ → Phase} {p : Phase} {v w : Sphere}

/-- Pairing one root and its momentum cancels all but one copy
of the coupling to the other two edges. -/
lemma pair_identity (u w : U) (D : E) (h A : ℝ) :
    ⟪w,X h D u w⟫ - ⟪u,Y A D u w⟫ =
      h/4 * ‖w‖^2 + 2*A*‖u‖^2 + 2*⟪B u w,D⟫ := by
  simp only [X,Y,inner_add_right,inner_sub_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,← adjoint,L_comm w u,B,real_inner_smul_left]
  ring

lemma paired₁ (H : Valid M e p) (h : ℝ) :
    ⟪(h • p).2.1,X₁ M (h • p)⟫ -
      ⟪(h • p).1.1,hY₁ M e h (h • p)⟫ =
      2*h^2*c₁ M*r₂ (h • p)*r₃ (h • p) := by
  have h₀ : ⟪p.2.1,X₁ M p⟫ - ⟪p.1.1,Y₁ M e p⟫ =
      2*c₁ M*r₂ p*r₃ p := by
    rw [X₁,Y₁,pair_identity]
    have hz := H.energy
    rw [K,d₁,vol] at hz
    rw [D₁,A₁,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      show B p.1.1 p.2.1 = b₁ p from rfl,show ‖p.1.1‖^2 = r₁ p from rfl,
      real_inner_comm (b₃ p) (b₁ p)]
    linear_combination 2 * hz
  simp only [X₁_scale,hY₁_scale,r₂_smul,r₃_smul,
    Prod.smul_fst,Prod.smul_snd,real_inner_smul_left,real_inner_smul_right]
  linear_combination h^6 * h₀


lemma paired₂ (H : Valid M e p) (h : ℝ) :
    ⟪(h • p).2.2.1,X₂ M (h • p)⟫ -
      ⟪(h • p).1.2.1,hY₂ M e h (h • p)⟫ =
      2*h^2*c₂ M*r₃ (h • p)*r₁ (h • p) := by
  have h₀ : ⟪p.2.2.1,X₂ M p⟫ - ⟪p.1.2.1,Y₂ M e p⟫ =
      2*c₂ M*r₃ p*r₁ p := by
    rw [X₂,Y₂,pair_identity]
    have hz := H.energy
    rw [K,d₂,vol] at hz
    rw [D₂,A₂,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      show B p.1.2.1 p.2.2.1 = b₂ p from rfl,show ‖p.1.2.1‖^2 = r₂ p from rfl,
      real_inner_comm (b₁ p) (b₂ p)]
    linear_combination 2 * hz
  simp only [X₂_scale,hY₂_scale,r₃_smul,r₁_smul,
    Prod.smul_fst,Prod.smul_snd,real_inner_smul_left,real_inner_smul_right]
  linear_combination h^6 * h₀


lemma paired₃ (H : Valid M e p) (h : ℝ) :
    ⟪(h • p).2.2.2,X₃ M (h • p)⟫ -
      ⟪(h • p).1.2.2,hY₃ M e h (h • p)⟫ =
      2*h^2*c₃ M*r₁ (h • p)*r₂ (h • p) := by
  have h₀ : ⟪p.2.2.2,X₃ M p⟫ - ⟪p.1.2.2,Y₃ M e p⟫ =
      2*c₃ M*r₁ p*r₂ p := by
    rw [X₃,Y₃,pair_identity]
    have hz := H.energy
    rw [K,d₃,vol] at hz
    rw [D₃,A₃,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      show B p.1.2.2 p.2.2.2 = b₃ p from rfl,show ‖p.1.2.2‖^2 = r₃ p from rfl,
      real_inner_comm (b₂ p) (b₃ p)]
    linear_combination 2 * hz
  simp only [X₃_scale,hY₃_scale,r₁_smul,r₂_smul,
    Prod.smul_fst,Prod.smul_snd,real_inner_smul_left,real_inner_smul_right]
  linear_combination h^6 * h₀

lemma sphere_pair (u w x y : U) (shift : E) (h R χ : ℝ) :
    ⟪w,h • (R • x) - χ • u⟫ -
      ⟪u,h • (R • y - (2:ℝ) • Lt u shift) - χ • w⟫ =
      h*R*(⟪w,x⟫ - ⟪u,y⟫) + 2*h*⟪Q u,shift⟫ := by
  simp only [inner_sub_right,real_inner_smul_right,Q,adjoint]
  rw [real_inner_comm w u]
  ring

end Meter

end ThreeBody.Space
