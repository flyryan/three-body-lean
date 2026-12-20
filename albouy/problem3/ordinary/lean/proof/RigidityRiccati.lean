import RigidityScalar

/-! Eliminating the three force coefficients gives one parabola and a common cubic. -/
namespace Three.Rigidity
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {a b c d p q t s x y z k l u v w r f g : E} {D : E → E}


structure Parabola (D : E → E) (a b c d x y : E) : Prop where
  bound : x^2≤y
  value : y=5*x^2+c*x+d
  slope : D x=3*x^2+(c+b)*x+(d+a)
  square : D y=2*a*x+2*b*y-2*x*y

lemma Rate.reduce (i : Rate D a b p q x y f) (l : Law D) (k : D p=r*p) :
    Parabola D a b (r+q-b) ((r*q-D q)/3-a) x y := by
  have u := congrArg D i.cross
  rw [prodD l,l.neg,l.add,prodD l,num_three l,i.cube,k,i.cross] at u
  have e : D x=3*x^2+((r+q-b)+b)*x+((r*q-D q)/3-a+a) := by
    apply mul_right_cancel₀ i.nz
    linear_combination u/3
  exact ⟨i.bound,by linear_combination e-i.radial,e,i.square⟩

def linear (D : E → E) (a b c d : E) := 12*d+8*a+c^2-b*c+D c

def constant (D : E → E) (a b c d : E) := c*(d+a)+D d-2*b*d

lemma Parabola.cubic (i : Parabola D a b c d x y) (l : Law D) :
    40*x^3+15*c*x^2+linear D a b c d*x+constant D a b c d=0 := by
  have j := congrArg D i.value
  rw [l.add,l.add,prodD l,prodD l,num_five l,Umbilic.two l,i.slope,i.square,i.value] at j
  unfold linear constant
  linear_combination -j

end
end Three.Rigidity
