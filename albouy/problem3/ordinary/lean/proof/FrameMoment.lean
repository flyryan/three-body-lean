import LevelDensity

/-! Solving the angular equation in the moving frame x, y, x × y.
Two freely specified momenta and a radial variation remain. -/
namespace Three.RealPhase.Data.Frame
noncomputable section

variable (ℓ x y : V ℝ) (a b : ℝ)
def one : V ℝ :=
  (det2 x y)⁻¹ • (((a*(y ⋆₃ y)-b*(x ⋆₃ y)) • x +
    (b*(x ⋆₃ x)-a*(x ⋆₃ y)) • y) - (ℓ ⋆₃ y) • (x ×₃ y))
def two (p : V ℝ) : V ℝ :=
  (y ⋆₃ y)⁻¹ • ((ℓ - x ×₃ p) ×₃ y)

variable {x y} (d : det2 x y ≠ 0)
include d
lemma read_one : x ⋆₃ one ℓ x y a b=a := by
  rw [one,dot_mul,dot_sub,dot_add,dot_mul,dot_mul,dot_mul,dot_comm x (x ×₃ y),cross_dot_l,
    ←div_eq_inv_mul,div_eq_iff d]
  unfold det2
  ring
lemma read_two : y ⋆₃ one ℓ x y a b=b := by
  rw [one,dot_mul,dot_sub,dot_add,dot_mul,dot_mul,dot_mul,dot_comm y (x ×₃ y),cross_dot_r,
    dot_comm y x,←div_eq_inv_mul,div_eq_iff d]
  unfold det2
  ring
lemma read_three : (x ×₃ y) ⋆₃ one ℓ x y a b= -(ℓ ⋆₃ y) := by
  rw [one,dot_mul,dot_sub,dot_add,dot_mul,dot_mul,dot_mul,cross_dot_l,cross_dot_r,cross_sq,
    ←div_eq_inv_mul,div_eq_iff d]
  unfold det2
  ring

omit d in
lemma solve_angular {p : V ℝ} (h : (x ×₃ y) ⋆₃ p= -(ℓ ⋆₃ y)) (v : y≠0) (t : ℝ) :
    x ×₃ p+y ×₃ (two ℓ x y p + t • y)=ℓ := by
  have k : y ⋆₃ (ℓ-x ×₃ p)=0 := by
    rw [dot_sub,dot_comm y ℓ,dot_cycle,cross_flip y x]
    have q : (-(x ×₃ y)) ⋆₃ p= -((x ×₃ y) ⋆₃ p) := by simp [dot3];ring
    rw [q,h,neg_neg,sub_self]
  rw [cross_sum,cross_scaled,cross_self,smul_zero,add_zero,two,cross_scaled,double_cross,k,
    zero_smul,sub_zero,smul_smul,inv_mul_cancel₀ (norm_positive v).ne',one_smul,add_sub_cancel]

omit d in
lemma one_in_plane (u : x ⋆₃ ℓ=0) (v : y ⋆₃ ℓ=0) : one ℓ x y a b ⋆₃ ℓ=0 := by
  rw [one,dot_comm ℓ y,v,zero_smul,sub_zero,mul_dot,add_dot,mul_dot,mul_dot,u,v]
  ring

omit d in
lemma two_in_plane {p : V ℝ} (u : x ⋆₃ ℓ=0) (v : y ⋆₃ ℓ=0) (k : p ⋆₃ ℓ=0) (t : ℝ) :
    (two ℓ x y p + t • y) ⋆₃ ℓ=0 := by
  have e : (ℓ - x ×₃ p) ×₃ y=ℓ ×₃ y - (x ×₃ p) ×₃ y := by
    rw [cross_flip,cross_diff,cross_flip y ℓ,cross_flip y (x ×₃ p)];abel
  rw [two,add_dot,mul_dot,mul_dot,e,sub_dot,cross_dot_l,cross_double,sub_dot,mul_dot,
    mul_dot,k,u,v]
  ring

omit d in
lemma one_zero (v : y ⋆₃ ℓ=0) : one ℓ x y 0 0=0 := by simp [one,dot_comm ℓ y,v]

end
end Three.RealPhase.Data.Frame
