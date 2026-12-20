import LineValueScale

/-! Rescale the two differential equations at an Euler direction or a binary direction. -/
namespace Three.LineValue
noncomputable section
open ZPlane LogPole LinePole LineBalance
variable {E : Type*} [Field E] {x A B f g p z : E} {D : E → E}


/-- A = Ju, B = J²/x, f = first, g = turn. -/
structure System (D : E → E) (x A B f g : E) : Prop where
  gap : x≠0
  factor : A = ratio D x*B
  first : D A = g*ratio D x+f
  second : D B = 2*g-A

def logD (D : E → E) (z x : E) := z*D x

theorem logD_law (t : Law D) (z : E) : Law (logD D z) := by
  constructor
  · intro u v;rw [logD,t.add,logD,logD,mul_add]
  intro u v;rw [logD,prodD t,logD,logD,RingHom.id_apply,RingHom.id_apply];ring

theorem System.central (k : System D x A B f g) (t : Law D) (u : D z=1) (n : z≠0) :
    Scale (logD D z) 2 (A/z) (B/z^2) (z*ratio D x) (g/z) f := by
  constructor
  · rw [k.factor]; field_simp
  · rw [logD,div_eq_mul_inv,prodD t,LineResidue.inv t n,u,k.first]
    field_simp
    ring
  rw [logD,div_eq_mul_inv,prodD t,LineResidue.inv t (pow_ne_zero 2 n),powerD t,u,k.second]
  field_simp
  ring

theorem System.binary (k : System D x A B f g) (t : Law D) (u : D z=1) :
    Scale (logD D z) (-1) (z^2*A) (z*B) (z*ratio D x) (z^2*g) (z^3*f) := by
  constructor
  · rw [k.factor];ring
  · rw [logD,prodD t,powerD t,u,k.first]; ring
  rw [logD,prodD t,u,k.second]
  ring

end
end Three.LineValue
