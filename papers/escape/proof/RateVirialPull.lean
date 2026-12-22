import RateRigidFinal

/-! The sum of a pair of opposite Newtonian force moments equals minus its contribution to the positive potential. -/
namespace Three.RateVirial
noncomputable section
open RealPhase Filter Topology Set RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap ScaleRay RateRigid
variable {m : Data} {q u v : Triple} {E s t : ℝ} {ℓ n : V ℝ} {S : Set Snapshot} {I : Set ℝ} {p w : ℝ → Triple} {b : Point}


lemma pair (m : Data) (a b : ℝ) {x y : V ℝ} (k : x≠y) :
    a*(x ⋆₃ m.pull b (y-x))-b*(y ⋆₃ m.pull a (y-x))= -(m.G*a*b/len (y-x)) := by
  have n:=(length_pos_iff _).mpr (sub_ne_zero.mpr k.symm)
  have u : len (y-x)^2=(y-x) ⋆₃ (y-x) := Real.sq_sqrt (RealPhase.sq_nonneg _)
  rw [sub_dot] at u
  rw [pull,pull,dot_mul,dot_mul]
  field_simp
  linear_combination m.G*a*b*u

lemma force (m : Data) (o : q.apart) : moment m q (m.acceleration q)= -m.potential q := by
  have minus (x y : V ℝ) : x ⋆₃ (-y)= -(x ⋆₃ y) := by simp [dot3];ring
  simp only [moment,acceleration,dot_add,dot_sub,minus,potential]
  linear_combination pair m m.m₁ m.m₂ o.1 + pair m m.m₂ m.m₃ o.2.1 +
    pair m m.m₁ m.m₃ o.2.2

lemma positive (m : Data) (o : q.apart) : 0<m.potential q := by
  have g {x y : V ℝ} (k : x≠y) : 0<len (y-x) :=
    (Real.sqrt_nonneg _).lt_of_ne ((length_pos_iff _).mpr (sub_ne_zero.mpr k.symm)).symm
  exact add_pos (add_pos (div_pos (mul_pos (mul_pos m.hG m.h₁) m.h₂) (g o.1))
    (div_pos (mul_pos (mul_pos m.hG m.h₂) m.h₃) (g o.2.1)))
    (div_pos (mul_pos (mul_pos m.hG m.h₁) m.h₃) (g o.2.2))

end
end Three.RateVirial
