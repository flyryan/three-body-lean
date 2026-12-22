import ImpulseSieveForce

/-! The transverse acceleration and two scalar invariants on each edge. -/
namespace Three.ImpulseSieve
noncomputable section
open RealPhase hiding State
open Filter Topology ImpulseGeometry ImpulseBridge
variable {q v : Point} {e f : Edge} {x y w n : V ℝ} {c : ℝ}

lemma Pass.direction (h : Pass q v) (m : Data) (e : Edge) :
    ∃ c : ℝ, c ≠ 0 ∧ D (PathForce.A m) e (q,v) = c • (pole v ×₃ edgeAt v e) := by
  let Y := D (PathForce.A m) e (q,v)
  have h₁ : edgeAt v e ×₃ Y = torque m v e • pole v := by
    simp only [Y,D,normal,cross_diff,cross_scaled,cross_self,smul_zero,sub_zero,relative_torque]
  have h₂ : edgeAt v e ⋆₃ Y = 0 := ImpulseGeometry.transverse (h.moves e) _
  have wd : ((edgeAt v e ×₃ Y) ×₃ edgeAt v e) =
      (torque m v e • pole v) ×₃ edgeAt v e := by rw [h₁]
  rw [cross_double,h₂,zero_smul,sub_zero,scaled_cross] at wd
  have hn := self_ne (h.moves e)
  refine ⟨_,div_ne_zero (h.torque_ne m e) hn,?_⟩
  rw [div_eq_mul_inv,mul_comm,mul_smul,← wd,inv_smul_smul₀ hn]

lemma project_dot (hn : n ⋆₃ x = 0) (w : V ℝ) :
    normal x w ⋆₃ n = n ⋆₃ w := by
  rw [dot_comm,normal,dot_sub,dot_mul,hn,mul_zero,sub_zero]

lemma orth_area (hx : x≠0) (hn : n ⋆₃ x = 0) (w : V ℝ) (c : ℝ) :
    normal x w ×₃ (c • (n ×₃ x)) = (-(c*(n ⋆₃ w))) • x := by
  rw [cross_scaled,double_cross,dot_comm (normal x w) x,ImpulseGeometry.transverse hx,
    zero_smul,zero_sub,project_dot hn,smul_neg,smul_smul,neg_smul]

lemma two_forms (hx : x≠0) (hn : n ⋆₃ x = 0) (w : V ℝ) (c : ℝ) :
    let B := normal x w
    let D := c • (n ×₃ x)
    (B ⋆₃ D)^2 = c^2 * numer n x w ∧
    (B ×₃ D) ⋆₃ (B ×₃ D) = c^2 * denom n x w := by
  dsimp only
  constructor
  · rw [dot_mul,project_dot (cross_dot_r _ _),numer,mul_pow]
  · rw [orth_area hx hn,mul_dot,dot_mul,denom,norm2]
    ring

lemma positive (hx : x≠0) (hw : n ⋆₃ w ≠ 0) : 0 < denom n x w :=
  mul_pos (lt_of_le_of_ne (RealPhase.sq_nonneg x) (self_ne hx).symm) (sq_pos_of_ne_zero hw)

end
end Three.ImpulseSieve
