import PlaneDiscriminant
import Mathlib.Algebra.Polynomial.SpecificDegree

/-! The collision of a plus and a minus root is exactly an
irreducible quadratic in the projective parameter. This includes
the two roots of a single edge. -/
namespace Three.ZPlane.Body
noncomputable section
open Polynomial
variable {K E : Type*} [Field K] [Field E] (P : Body K)

def A (i j) := P.a j*P.d*P.ξ i-P.b i*P.x*P.η j
def B (i j) := (P.b i*P.r-P.a i*P.x)*P.η j-(P.b j*P.d-P.a j*P.y)*P.ξ i
def C₀ (i j) := P.a i*P.r*P.η j-P.b j*P.y*P.ξ i
def meet (i j : Fin 3) : K[X] := C (P.A i j)*X^2+C (P.B i j)*X+C (P.C₀ i j)

lemma expansion (i j) (z : K) :
    P.collision z i j=P.A i j*z^2+P.B i j*z+P.C₀ i j := by
  unfold collision A B C₀ u v l m t s
  ring

lemma discriminant (i j) :
    P.discr i j=P.B i j*P.B i j-4*P.A i j*P.C₀ i j := by
  unfold discr A B C₀ ξ η Jξ Jη
  ring

lemma meet_eval (φ : K[X] →+* E) (i j) :
    φ (P.meet i j)=(P.map (φ.comp C)).collision (φ X) i j := by
  rw [expansion]
  simp only [meet,A,B,C₀,ξ,η,map,Function.comp_apply,map_mul,map_add,map_sub,
    map_pow,RingHom.comp_apply]

lemma meet_map (φ : K →+* E) (i j) :
    Polynomial.map φ (P.meet i j)=(P.map φ).meet i j := by
  simp only [meet,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_pow,map_C,map_X,
    A,B,C₀,map,Function.comp_apply,ξ,η,map_mul,map_add,map_sub]

variable {P} [CharZero K] {S : Subring K}
namespace Model
variable (M : P.Model S)
include M

lemma lead (i j) : P.A i j≠0 := by
  intro a
  apply M.nonsquare i j (P.B i j)
  rw [P.discriminant,a,mul_zero,zero_mul,sub_zero]

lemma meet_degree (i j) : (P.meet i j).natDegree=2 :=
  natDegree_quadratic (M.lead i j)
lemma meet_prime (i j) : Prime (P.meet i j) := by
  apply Irreducible.prime
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [M.meet_degree];decide
  intro z e
  change eval z (P.meet i j)=0 at e
  simp only [meet,eval_add,eval_mul,eval_pow,eval_C,eval_X] at e
  apply M.nonsquare i j (2*P.A i j*z+P.B i j)
  rw [discriminant]
  linear_combination -4*P.A i j*e
end Model
end
end Three.ZPlane.Body
