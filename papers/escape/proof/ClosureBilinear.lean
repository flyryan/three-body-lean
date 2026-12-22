import ClosureNecessary

/-! A linear variation can preserve angular momentum exactly, including its quadratic term. -/
namespace Three.Closure
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Incidence Curve Sphere MvPolynomial Filter Topology
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}
  {n e x₀ y₀ z₀ : V ℝ} {i : Fin 4}
  {I : Ideal R} {x₁ y₁ : V ℝ} {p : R} {a b : ℝ} {F : Normals}
  {Q : Ideal CartesianRing} {d : ℕ} {W : Set (V ℝ)}
  {Z : Set Snapshot} {q₀ : State} {z u v₀ : Point}


def angular (m : Data) (x u : Point) := Sphere.spin m (RingHom.id ℝ) x u

lemma flat_add (k : Flat n x) (l : Flat n y) (a : ℝ) : Flat n (x+a • y) := by
  have i : Ruler.x (x+a • y)=Ruler.x x+a • Ruler.x y := rfl
  have j : Ruler.y (x+a • y)=Ruler.y x+a • Ruler.y y := rfl
  rw [Flat,i,j,dot_add,dot_add,dot_mul,dot_mul,k.1,k.2,l.1,l.2]
  simp

lemma flat_scale (k : Flat n x) (a : ℝ) : Flat n (a • x) := by
  have i : Ruler.x (a • x)=a • Ruler.x x := rfl
  have j : Ruler.y (a • x)=a • Ruler.y x := rfl
  rw [Flat,i,j,dot_mul,dot_mul,k.1,k.2]
  simp

lemma skew (m : Data) (x y : Point) : angular m x y= -angular m y x := by
  simp only [angular,Sphere.spin,Ruler.rot]
  rw [cross_flip (Ruler.x x),cross_flip (Ruler.y x),
    cross_flip (Ruler.x x+Ruler.y x),smul_neg,smul_neg,smul_neg]
  abel

lemma left (m : Data) (x z u : Point) (a : ℝ) :
    angular m (x+a • z) u=angular m x u+a • angular m z u := by
  rw [skew,skew m x u,skew m z u,angular,spin_change,smul_neg]
  simp only [angular]
  abel

lemma left_scale (m : Data) (x u : Point) (a : ℝ) :
    angular m (a • x) u=a • angular m x u := by
  rw [skew,skew m x u,angular,spinScale,smul_neg]
  rfl

lemma angular_line (k : angular m x u=0) (l : angular m z y=0)
    (b : angular m z u= -angular m x y) (a : ℝ) : angular m (x+a • z) (u+a • y)=0 := by
  rw [left]
  have i (q) : angular m q (u+a • y)=angular m q u+a • angular m q y :=
    spin_change m (RingHom.id ℝ) q u y a
  rw [i,i,k,l,b,smul_zero,zero_add,add_zero,smul_neg,add_neg_cancel]

end
end Three.Closure
