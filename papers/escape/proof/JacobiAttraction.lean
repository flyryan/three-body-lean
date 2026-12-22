import JacobiDirections

/-! Each pair's contribution to the size equation and the horizontal
components of shape acceleration. -/
namespace Three.Jacobi
noncomputable section
open Umbilic RealPhase RealPhase.Fibre
variable {E : Type} [Field E] {a b r : E} [CharZero E]

def pull (a b k r t : E) (x y : V E) := (t*(k/r^3)) • (a • x+b • y)
def shapePull (a b k r s : E) (x y : V E) :=
  (scale a b*k/r^3) • (shape x y s-size x y • point a b)

omit [CharZero E] in
lemma projection (t k r a b : E) (x y z : V E) :
    z ⋆₃ pull a b k r t x y=t*(k/r^3)*(a*(z ⋆₃ x)+b*(z ⋆₃ y)) := by
  rw [pull,dot_mul,dot_add,dot_mul,dot_mul]

lemma virialPart (k : E) (x y : V E)
    (e : r^2=(a • x+b • y) ⋆₃ (a • x+b • y)) :
    x ⋆₃ pull a b k r a x y+y ⋆₃ pull a b k r b x y=k/r := by
  have b₁ : k/r^3*r^2=k/r := by
    by_cases z : r=0
    · simp [z]
    field_simp
  rw [projection,projection,←b₁,e,add_dot,mul_dot,mul_dot,dot_add,dot_add,
    dot_mul,dot_mul,dot_mul,dot_mul]
  ring

lemma horizontal₁ (k r s : E) (x y : V E) (n : a^2+b^2≠0) :
    x ⋆₃ pull a b k r a x y-y ⋆₃ pull a b k r b x y=shapePull a b k r s x y 0 := by
  rw [projection,projection,dot_comm y x]
  change _=scale a b*k/r^3*((x ⋆₃ x-y ⋆₃ y)-size x y*point a b 0)
  unfold scale size
  linear_combination (k/r^3*((x ⋆₃ x+y ⋆₃ y)/2))*point₁ n

lemma horizontal₂ (k r s : E) (x y : V E) (n : a^2+b^2≠0) :
    x ⋆₃ pull a b k r b x y+y ⋆₃ pull a b k r a x y=shapePull a b k r s x y 1 := by
  rw [projection,projection,dot_comm y x]
  change _=scale a b*k/r^3*(2*(x ⋆₃ y)-size x y*point a b 1)
  unfold scale size
  linear_combination (k/r^3*((x ⋆₃ x+y ⋆₃ y)/2))*point₂ n

end
end Three.Jacobi
