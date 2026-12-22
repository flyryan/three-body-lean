import PolePairValue

/-! A third shift contributes no residue to this pair. -/
namespace Three.PolePair
noncomputable section
open Filter Topology RealPole PoleTerm PoleRule 
variable {a b c d h ℓ s t u v w x y p q r A B : ℝ} {f g : ℝ → ℝ} 


lemma other (x : a≠h) (y : b≠h) (p q r u v : ℝ) :
    Read h (pair a b p q r u v) 0 := by
  have z : Read h (pair a b p q r u v) (p*0+q*0+r*0+u*0+v*0) :=⟨plus (plus (plus (plus (times p (off x y 2 2)) (times q (off x y 3 1)))
    (times r (off x y 1 3))) (times u (off x y 2 1))) (times v (off x y 1 2))⟩
  simp only [mul_zero,add_zero] at z
  exact z

end
end Three.PolePair
