import RatioLaunchFinal

/-! Two differentiated kinetic entries, without planarity. -/
namespace Three.SpaceSpeeds
noncomputable section
open Three RatioMotion RatioForces RatioLocal 
variable {E : Type} [Field E] [CharZero E] {D F : E → E}
  {a b c d e r l w z A C δ J W η s c₀ a₀ δ₀ : E} {X Y U P : V E} {k u v L M : E}


def average (U P : V E) := (U ⋆₃ U+P ⋆₃ P)/2

variable (m : RatioMotion.Motion D X Y U P a b e d r c)
include m

lemma mean :
    r^3*D (average U P)=(a+d+(b+e)*c)*r*D r+
    (b+e)*r^2*D c/2-(b-e)*impulse X Y U P := by
  have z:=congrArg D (show average U P+average U P=U ⋆₃ U+P ⋆₃ P by unfold average; ring)
  rw [m.law.add,m.law.add,RatioMotion.dot m.law,RatioMotion.dot m.law,
    dot_comm (D ∘ U),dot_comm (D ∘ P)] at z
  have j:=m.accU U
  have i:=m.accP P
  rw [dot_comm U X,dot_comm U Y,m.xu,m.yu] at j
  rw [dot_comm P X,dot_comm P Y,m.xp,m.yp] at i
  linear_combination r^3*z/2+j+i

lemma product :
    r^3*D (U ⋆₃ P)=(a+d)*(c*r*D r+r^2*D c/2)+
    (a-d)*impulse X Y U P+(b+e)*r*D r := by
  rw [RatioMotion.dot m.law,dot_comm (D ∘ U)]
  have j:=m.accU P
  have i:=m.accP U
  rw [dot_comm P X,dot_comm P Y,m.xp,m.yp] at j
  rw [dot_comm U X,dot_comm U Y,m.xu,m.yu] at i
  linear_combination j+i

end
end Three.SpaceSpeeds
