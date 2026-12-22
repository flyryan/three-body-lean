import OvalMetric

/-! The mass form is strictly positive and is constant on a vertical displacement on the energy level. -/
namespace Three.Oval
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch
variable {E : Type} [Field E] {m : Data} {g : ℝ →+* E} {Z : E → E}
  {q u v w : Idx → E} {t : Edge}


lemma positive [LinearOrder E] [IsStrictOrderedRing E] (m : Data) (g : ℝ →+* E)
    (u : v≠0) : 0<weight m g v v := by
  have a := Jacobi.positive g (mul_pos m.h₁ m.h₂)
  have b := Jacobi.positive g (mul_pos m.h₂ m.h₃)
  have c := Jacobi.positive g (mul_pos m.h₁ m.h₃)
  have l : B .x v≠0 ∨ B .y v≠0 := by
    by_contra! h
    exact u (funext fun i => by cases i with
      | inl j => exact congrFun h.1 j
      | inr j => exact congrFun h.2 j)
  apply add_pos_of_pos_of_nonneg _ (mul_nonneg c.le (nn _))
  rcases l with x|y
  · exact add_pos_of_pos_of_nonneg (mul_pos a (Umbilic.pos x)) (mul_nonneg b.le (nn _))
  exact add_pos_of_nonneg_of_pos (mul_nonneg a.le (nn _)) (mul_pos b (Umbilic.pos y))

lemma fixed (d : Law Z) (l : ∀ a, Z (g a)=0)
    (a : Z ∘ u=0) (b : Z ∘ v=0) : Z (weight m g u v)=0 := by
  have k (t) {x : Idx → E} (p : Z ∘ x=0) : Z ∘ B t x=0 := by
    rw [diffB d,p]
    exact zero_axis t false
  simp only [weight,d.add,prodD d,l,dif_dot d,k _ a,k _ b,zero_dot,dot_zero,
    mul_zero,zero_mul,add_zero]

lemma ordinary (m : Data) {r : Triple} (z : m.Centered r) :
    weight m (RingHom.id ℝ) r.pair r.pair=2*m.mass*m.kinetic r := by
  have h := Ruler.kinetic_all m r
  unfold Centered at z
  rw [z,zero_dot,sub_zero] at h
  exact h

end
end Three.Oval
