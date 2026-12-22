import SpanSpaceOrder

/-! Reflect all vectors through the same plane. A zero normal denotes the identity. -/
namespace Three.SpanSpace
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place Sphere
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}
  {n e x₀ y₀ z₀ : V ℝ} {i : Fin 4}


def mirror (n x : V ℝ) := x - (2*(n ⋆₃ x)/(n ⋆₃ n)) • n

lemma mirror_add (n x y : V ℝ) : mirror n (x+y)=mirror n x+mirror n y := by
  rw [mirror,dot_add,mul_add,add_div,add_smul,mirror,mirror]
  abel

lemma mirror_sub (n x y : V ℝ) : mirror n (x-y)=mirror n x-mirror n y := by
  rw [mirror,dot_sub,mul_sub,sub_div,sub_smul,mirror,mirror]
  abel

lemma mirror_smul (n : V ℝ) (c : ℝ) (x : V ℝ) : mirror n (c • x)=c • mirror n x := by
  rw [mirror,dot_mul,mirror,smul_sub,smul_smul]
  congr 2
  ring

lemma mirror_zero (e : V ℝ) : mirror e 0=0 := by
  rw [mirror,dot_zero,mul_zero,zero_div,zero_smul,sub_zero]

lemma normal_zero (x : V ℝ) : mirror 0 x=x := by
  rw [mirror,smul_zero,sub_zero]

lemma mirror_dot (e x y : V ℝ) : mirror e x ⋆₃ mirror e y=x ⋆₃ y := by
  by_cases n : e=0
  · rw [n,normal_zero,normal_zero]
  have a := (norm_positive n).ne'
  rw [mirror,mirror,sub_dot,dot_sub,mul_dot,dot_sub,dot_mul,dot_mul,dot_comm x e]
  field_simp
  ring

lemma mirror_injective (e : V ℝ) : Function.Injective (mirror e) := by
  intro x y k
  apply sub_eq_zero.mp
  by_contra n
  have a := (norm_positive n).ne'
  rw [←mirror_dot e,mirror_sub,k,sub_self,zero_dot] at a
  exact a rfl

end
end Three.SpanSpace
