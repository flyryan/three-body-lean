import TorqueEliminate

/-! The force and tangent equations for a rotating change of scale constrain both the energy and the sphere intercept. -/
namespace Three.Torque
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E] {D : E → E}
  {p q r i h z w v x b y a c t : E}


set_option maxHeartbeats 1400000 in
lemma sphere (d : Law D) (hr : 0<r) (hi : i≠0) (hw : w≠0)
    (j : D r=0) (e : D h=0) (k : D i=2*i) (u : D x= -i)
    (g : D p= -p) (b : D w=w-z*r*x) (f : D v= -(2*v)-z*r*(p-h))
    (l : z*w= -(x+i)) (q : z*v=p-2*h) :
    h=0 ∧ (2*x+i=0 ∨ p=0) := by
  have j₂ : D 2=0 := by simpa using natural d 2
  have m : (x+i)*v+w*(p-2*h)=0 := by linear_combination v*l-w*q
  have m' := congrArg D m
  rw [d.add,prodD d,d.add,u,k,f,prodD d,b,d.sub,g,prodD d,j₂,e,d.zero] at m'
  let Y := w^2+r*(x+i)^2
  have dY : D Y=2*Y := by
    dsimp only [Y]
    rw [d.add,Umbilic.two d,b,prodD d,j,Umbilic.two d,d.add,u,k]
    linear_combination -2*r*x*l
  have f₀ : Y≠0 := (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hw)
    (mul_nonneg hr.le (sq_nonneg (x+i)))).ne'
  apply isolate d (i:=i) (y:=Y) (r:=r) (by rw [d.add,prodD d,j₂,u,k];ring)
    j e k g dY hr.ne' hi f₀
  dsimp only [Y]
  linear_combination 8*(x+i)*w*m'+8*(2*x+i)*w*m+
    8*(x+i)*r*((x+i)*(p-h)+x*(p-2*h))*l

end
end Three.Torque
