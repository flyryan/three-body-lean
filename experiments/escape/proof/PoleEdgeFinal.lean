import PoleEdgeCross

/-! The same denominator governs the signed residue at each endpoint. -/
namespace Three.PoleEdge
noncomputable section
open Filter Topology RealPole PoleTerm PoleRule PolePair
variable {a b c d h ℓ s t u v w x y p q r A B : ℝ} {f g : ℝ → ℝ} {C D : ℝ}

lemma cross_at (l : b≠a) (x y C D p q : ℝ) :
    Read a (cross a b x y C D p q) (-twist x y C D p q / (shift3 a b x y)^3) := by
  rw [←cross_coeff]
  exact first l _ _ _ _ _

lemma cross_end (l : b≠a) (x y C D p q : ℝ) :
    Read b (cross a b x y C D p q) (-(-twist x y C D p q / (shift3 a b x y)^3)) := by
  rw [←cross_coeff]
  exact second l _ _ _ _ _

lemma line_at (l : b≠a) (x y C D : ℝ) :
    Read a (line a b x y C D) ((D*x-C*y) / ((x*y)*(shift3 a b x y)^2)) := by
  rw [←line_coeff]
  exact first l _ _ _ _ _

lemma line_end (l : b≠a) (x y C D : ℝ) :
    Read b (line a b x y C D) (-((D*x-C*y) / ((x*y)*(shift3 a b x y)^2))) := by
  rw [←line_coeff]
  exact second l _ _ _ _ _

end
end Three.PoleEdge
