import OrbitDenseAngle

/-! The rotations compose and preserve every squared side length. -/
namespace Three.OrbitDense
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.FullNormal _root_.Three.AxesPlane RealPhase.Fibre RealPhase.Data.Frame MvPolynomial _root_.Three.OrbitTest
variable {m : Data} {S : Set Snapshot} {h : ℝ} {ℓ : V ℝ}
  {p f : R} {Q W : Point} {a b c d k : ℝ}


lemma compose (t : Angle Q a b) (u : Angle (rotate Q a b) c d) :
    Angle Q (c*a-d*b*size Q) (c*b+d*a) ∧
    rotate (rotate Q a b) c d=rotate Q (c*a-d*b*size Q) (c*b+d*a) := by
  have h : size (rotate Q a b)=size Q := by rw [size,same_axis t,size]
  constructor
  · rw [Angle,h] at u
    rw [Angle] at t ⊢
    linear_combination (c^2+size Q*d^2)*t+u
  rw [rotate,next t,rotate,rotate]
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma Vanishes.all (e : Vanishes Q f) (t : Angle Q a b) :
    Vanishes (rotate Q a b) f := by
  intro c d u
  obtain ⟨i,j⟩ := compose t u
  rw [j]
  exact e _ _ i

lemma side (t : Angle Q a b) (i : Edge) :
    B i (rotate Q a b) ⋆₃ B i (rotate Q a b)=B i Q ⋆₃ B i Q := by
  have e : B i (rotate Q a b)=a • B i Q+b • (Circle.pole Q ×₃ B i Q) := by
    rw [←rotor_edge]
    change B i (a • Q+b • direction Q)=a • B i Q+b • B i (direction Q)
    cases i
    · rfl
    · rfl
    change (a • Ruler.x Q+b • Ruler.x (direction Q))+
      (a • Ruler.y Q+b • Ruler.y (direction Q))=a • (Ruler.x Q+Ruler.y Q)+
      b • (Ruler.x (direction Q)+Ruler.y (direction Q))
    rw [smul_add,smul_add,add_add_add_comm]
  rw [e,add_dot,mul_dot,mul_dot,dot_add,dot_add,dot_mul,dot_mul,dot_mul,dot_mul,
    cross_dot_r,dot_comm (B i Q) (Circle.pole Q ×₃ _),cross_dot_r,cross_sq,
    (Circle.in_plane Q).side i]
  rw [Angle,size] at t
  linear_combination (B i Q ⋆₃ B i Q)*t

end
end Three.OrbitDense
