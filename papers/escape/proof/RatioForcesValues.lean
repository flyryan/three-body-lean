import RatioMotionFinal

/-! The acceleration matrix on the two sides measured from a common vertex. -/
namespace Three.RatioForces
noncomputable section
open Three RatioLocal RatioShape RatioScale RatioMotion
variable {E : Type} [Field E] [CharZero E] {D F : E → E}
  {a b c d e r l w z A C δ J W η s c₀ a₀ δ₀ : E} {X Y U P : V E} {k u v L : E} {g : Clock D s}


def aa (k u v s : E) := -(k+u)-v/s^3
def bb (v L s : E) := v*L/s^3-v/L^2
def ee (u L s : E) := (u/L)/s^3-u/L
def dd (k u v L s : E) := -(k+v)/L^3-u/s^3
def center (L : E) := (1+L^2)/(2*L)
def lead (u v L : E) := v*L+u/L
def offset (u v L : E) := (L^2-1)/(2*L)*lead u v L
def eta (L s : E) := -s^2/L

structure Parameters (D : E→E) (k u v L : E) : Prop where
  common : D k=0
  first : D u=0
  second : D v=0
  ratio : D L=0
  nz : L≠0
  unequal : L^2-1≠0
  positive : lead u v L≠0

lemma offset_formula (n : L≠0) :
    -v- -u+(v*L-u/L)*center L=offset u v L := by
  rw [center,offset,lead]
  field_simp
  ring

lemma center_square (n : L≠0) :
    1-(center L)^2= -((L^2-1)/(2*L))^2 := by
  rw [center]
  field_simp
  ring

lemma Parameters.gap (p : Parameters D k u v L) : (L^2-1)/(2*L)≠0 :=
  div_ne_zero p.unequal (mul_ne_zero (by norm_num) p.nz)

end
end Three.RatioForces
