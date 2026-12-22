import ShearPrimeAlong

/-! Keep track of a degree bound in the shear parameter. -/
namespace Three.ShearPrime
noncomputable section
open Polynomial SquareClasses ZPlane
variable {E : Type} [Field E]
  {p q r a b : E[X]} {x y v w : V E} {D : E → E} {d : Law D} {l h : E} {i j : ℕ}


lemma Low.constant (d : Law D) (v : D l=0) : Low d l 0 :=
  ⟨C l,(track d).c_mem v,by simp,eval_C⟩

lemma Low.linear (d : Law D) (v : D l=h) (w : D h=0) : Low d l 1 := by
  refine ⟨C l+C h*X,(track d).shift_mem v w,?_,by simp⟩
  exact (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_C_mul_le _ _ |>.trans (by simp)))

lemma Low.mem (z : Low d l i) : l∈field d := by
  obtain ⟨P,u,_,rfl⟩ := z
  exact (track d).line_ratio u

lemma Low.add (u : Low d l i) (v : Low d h i) : Low d (l+h) i := by
  obtain ⟨P,p₀,p₁,rfl⟩ := u
  obtain ⟨Q,q₀,q₁,rfl⟩ := v
  exact ⟨P+Q,(track d).lines.add_mem p₀ q₀,(natDegree_add_le _ _).trans (max_le p₁ q₁),
    eval_add⟩

lemma Low.mul (u : Low d l i) (v : Low d h j) : Low d (l*h) (i+j) := by
  obtain ⟨P,p₀,p₁,rfl⟩ := u
  obtain ⟨Q,q₀,q₁,rfl⟩ := v
  exact ⟨P*Q,(track d).lines.mul_mem p₀ q₀,(natDegree_mul_le).trans (Nat.add_le_add p₁ q₁),
    eval_mul⟩

lemma Low.left (u : Low d l 0) (v : Low d h j) : Low d (l*h) j := by
  simpa only [zero_add] using u.mul v

lemma Low.right (u : Low d l i) (v : Low d h 0) : Low d (l*h) i :=
  u.mul v

end
end Three.ShearPrime
