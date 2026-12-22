import RigidityWork

/-! Comparing the accelerations of equal sides identifies the opposite masses. -/
namespace Three.Rigidity
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction
variable {E : Type} [Field E] {m : Data} {g : ℝ →+* E} {D : E → E}
  {a b c d u v s t : E} {Q A U W : Idx → E} {f r j : Edge → E}
open Axial Ruler Sphere


def square (Q : Idx → E) (i : Edge) := B i Q ⋆₃ B i Q
def work (Q A : Idx → E) (i : Edge) := B i Q ⋆₃ B i A

set_option maxHeartbeats 1800000 in
lemma projection (m : Data) (g : ℝ →+* E) (Q : Idx → E)
    {i j k : Edge} (x : i≠j) (y : i≠k) (z : j≠k) (e : f i=f j) :
    2*(work Q (pull m g f Q) i-work Q (pull m g f Q) j)=
    (g (Jacobi.opposite m i)-g (Jacobi.opposite m j))*(f i-f k)*square Q k-
    ((g (Jacobi.opposite m i)+g (Jacobi.opposite m j))*(f i+f k)+
      2*g (Jacobi.opposite m k)*f i)*(square Q i-square Q j) := by
  have ix (q : Idx → E) : B .x q=Ruler.x q := rfl
  have iy (q : Idx → E) : B .y q=Ruler.y q := rfl
  have iz (q : Idx → E) : B .z q=Ruler.x q+Ruler.y q := rfl
  have u : Ruler.x (pull m g f Q)=aa m g f • Ruler.x Q+ab m g f • Ruler.y Q := rfl
  have v : Ruler.y (pull m g f Q)=ba m g f • Ruler.x Q+bb m g f • Ruler.y Q := rfl
  cases i <;> cases j <;> cases k <;>
    first | exact (x rfl).elim | exact (y rfl).elim | exact (z rfl).elim |
      (simp only [Jacobi.opposite,square,work,ix,iy,iz,u,v,aa,ab,ba,bb,e,add_dot,dot_add,
        dot_mul,dot_comm (Ruler.y Q) (Ruler.x Q)];ring)

end
end Three.Rigidity
