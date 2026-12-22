import OrbitTestFinal

/-! Ordinary rotations of the two consecutive relative position vectors. -/
namespace Three.OrbitDense
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.FullNormal _root_.Three.AxesPlane RealPhase.Fibre RealPhase.Data.Frame MvPolynomial _root_.Three.OrbitTest
variable {m : Data} {S : Set Snapshot} {h : ℝ} {ℓ : V ℝ}
  {p f : R} {Q W : Point} {a b c d k : ℝ}


def size (Q : Point) := Circle.pole Q ⋆₃ Circle.pole Q

def direction (Q : Point) := rotor (Circle.pole Q) Q

def rotate (Q : Point) (a b : ℝ) := a • Q+b • direction Q

def Angle (Q : Point) (a b : ℝ) := a^2+size Q*b^2=1

def Vanishes (Q : Point) (f : R) := ∀ a b, Angle Q a b → eval (rotate Q a b) f=0

lemma start (v : Vanishes Q f) : eval Q f=0 := by
  simpa only [rotate,one_smul,zero_smul,add_zero] using
    v 1 0 (show Angle Q 1 0 by unfold Angle;ring)

lemma same_axis (t : Angle Q a b) : Circle.pole (rotate Q a b)=Circle.pole Q := by
  let n := Circle.pole Q
  let x := Ruler.x Q
  let y := Ruler.y Q
  have i : n ⋆₃ x=0 := (Circle.in_plane Q).1
  have j : n ⋆₃ y=0 := (Circle.in_plane Q).2
  have l : (n ×₃ x) ×₃ (n ×₃ y)=(n ⋆₃ n) • n := by
    rw [double_cross,cross_dot_l,zero_smul,sub_zero,←dot_cycle]
    rfl
  have e : (n ×₃ x) ×₃ y= -(x ×₃ (n ×₃ y)) := by
    rw [cross_double,double_cross,dot_comm y n,dot_comm x n,i,j,dot_comm y x,zero_smul,zero_smul,zero_sub,sub_zero]
  change (a • x+b • (n ×₃ x)) ×₃ (a • y+b • (n ×₃ y))=n
  rw [sum_cross,cross_sum,cross_sum,scaled_cross,scaled_cross,scaled_cross,scaled_cross,
    cross_scaled,cross_scaled,cross_scaled,cross_scaled,l,e,smul_neg,smul_neg,
    show x ×₃ y=n from rfl]
  change a^2+(n ⋆₃ n)*b^2=1 at t
  funext u
  simp only [Pi.add_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul]
  linear_combination n u*t

lemma next (t : Angle Q a b) : direction (rotate Q a b)=
    a • direction Q+b • ((-size Q) • Q) := by
  rw [direction,same_axis t,rotate,Torque.turns,direction,double_rotor (Circle.in_plane Q)]
  rfl

end
end Three.OrbitDense
