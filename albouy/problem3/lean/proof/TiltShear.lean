import TiltWitness

/-! Two configurations in the same position plane test the new
equation. They cannot both satisfy it for arbitrary changes of
columns unless angular momentum is normal to that plane. -/
namespace Three.RealPhase.Data.Tilt
noncomputable section
open MvPolynomial Restriction

lemma shear_zero {a b c : ℝ} {l x z : V ℝ} (u : l ⋆₃ z=0) :
    K a b c l x z= -((l ⋆₃ x)^2*(c*(z ⋆₃ x)+b*(z ⋆₃ z))) := by
  simp only [K,u,sub_dot,zero_smul,zero_dot,dot_add,dot_mul,mul_dot]
  ring

lemma shear_test {a b c : ℝ} (k : c≠0) {l x y : V ℝ} (t : x ×₃ y≠0)
    (g : ∀ i j u v : ℝ, K a b c l (i • x+j • y) (u • x+v • y)=0) :
    l ⋆₃ x=0 ∧ l ⋆₃ y=0 := by
  let r := l ⋆₃ x
  let s := l ⋆₃ y
  let w := r • x+s • y
  let z := s • x+(-r) • y
  have b₀ : l ⋆₃ z=0 := by
    dsimp only [z,s,r];rw [dot_add,dot_mul,dot_mul];ring
  have B : l ⋆₃ w=r^2+s^2 := by
    dsimp only [w,s,r];rw [dot_add,dot_mul,dot_mul];ring
  by_cases e : z=0
  · have p : x ×₃ z=0 := by rw [e,cross_zero]
    have q : z ×₃ y=0 := by rw [e,zero_cross]
    dsimp only [z] at p q
    rw [cross_sum,cross_scaled,cross_scaled,cross_self,smul_zero,zero_add] at p
    rw [sum_cross,scaled_cross,scaled_cross,cross_self,smul_zero,add_zero] at q
    exact ⟨neg_eq_zero.mp ((smul_eq_zero.mp p).resolve_right t),
      (smul_eq_zero.mp q).resolve_right t⟩
  have b₁ : K a b c l w z=0 := g r s s (-r)
  have b₂ : K a b c l (w+z) z=0 := by
    have m : w+z=(r+s) • x+(s+ -r) • y := by
      dsimp only [w,z];rw [add_smul,add_smul];abel
    rw [m]
    exact g _ _ _ _
  rw [shear_zero b₀] at b₁
  rw [shear_zero b₀,dot_add l,b₀,add_zero,dot_add z] at b₂
  have o : (l ⋆₃ w)^2*(c*(z ⋆₃ z))=0 := by linear_combination b₁-b₂
  have p := (mul_eq_zero.mp o).resolve_right (mul_ne_zero k (norm_positive e).ne')
  rw [B] at p
  change r=0 ∧ s=0
  have v : r^2+s^2=0 := by nlinarith
  constructor <;> nlinarith

def test (m : Data) (l : V ℝ) : R :=
  K (C (α m)) (C (β m)) (C (γ m)) (C ∘ l) Xd Yd

lemma read_test (m : Data) (l x y : V ℝ) :
    eval (pack x y) (test m l)=K (α m) (β m) (γ m) l x y := by
  rw [test,map_K,eval_C,eval_C,eval_C,
    show eval (pack x y) ∘ (C ∘ l)=l from funext fun _ => eval_C _,
    show eval (pack x y) ∘ Xd=x from funext fun _ => eval_X _,
    show eval (pack x y) ∘ Yd=y from funext fun _ => eval_X _]

end
end Three.RealPhase.Data.Tilt
