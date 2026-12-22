import NormalMotionCone

/-! Two triangles with the same oriented area give independent rates whenever the angular vector has an in-plane component. -/
namespace Three.NormalMotion
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {E : Type} [Field E] {φ : Phase →+* E} {F Z D : E → E}
open RealPhase.Fibre
open MvPolynomial Directions RealPhase.Data.Frame
variable {f : Normals} {t : ℝ} {x y z l : V ℝ}


lemma independent {a b c : ℝ} (w : x ×₃ y≠0) (u : l ⋆₃ x≠0)
    (v : l ⋆₃ y=0) (k : c≠0) :
    turn a b c l x y ×₃ turn a b c l (x+y) y≠0 := by
  have z : turn a b c l (x+y) y=turn a b c l x y+(c*(l ⋆₃ x)) • y := by
    simp only [turn,dot_add,v,add_zero,mul_zero,zero_add,smul_add]
    abel
  rw [z,cross_sum,cross_self,zero_add,cross_scaled]
  rw [turn,sum_cross,scaled_cross,scaled_cross,cross_self,smul_zero,add_zero,v,
    mul_zero,add_zero]
  exact smul_ne_zero (mul_ne_zero k u) (smul_ne_zero (mul_ne_zero k u) w)

lemma both {g : V ℝ} (u : g ×₃ x=0) (v : g ×₃ y=0)
    (k : x ×₃ y≠0) : g=0 := by
  by_contra b
  obtain ⟨a,t⟩ := Symmetry.Gram.Coordinates.proportional u (norm_positive b).ne'
  obtain ⟨c,w⟩ := Symmetry.Gram.Coordinates.proportional v (norm_positive b).ne'
  exact k (by rw [t,w,cross_scaled,scaled_cross,cross_self,smul_zero,smul_zero])

lemma mix_cross (a b c d : ℝ) (x y : V ℝ) :
    (a • x+b • y) ×₃ (c • x+d • y)=(a*d-b*c) • (x ×₃ y) := by
  rw [cross_sum,cross_scaled,cross_scaled,sum_cross,sum_cross,scaled_cross,scaled_cross,
    scaled_cross,scaled_cross,cross_self,cross_self,smul_zero,smul_zero,zero_add,add_zero,
    cross_flip y x,smul_neg,smul_neg,smul_smul,smul_smul,sub_smul,mul_comm c b,mul_comm d a]
  abel

end
end Three.NormalMotion
