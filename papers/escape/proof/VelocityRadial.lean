import VelocityEven

/-! The derivative on a collapsed velocity direction can be read
without dividing by the determinant. -/
namespace Three.ZPlane
noncomputable section
open Polynomial UV
variable {K : Type*} [Field K] {J : K → K}

lemma inverse_square_rate (d : Law J) {r a : K} (n : r≠0) (l : J a=0) :
    2*J (a/r)*r^3= -a*J (r*r) := by
  have h : J (a/r)*r+a/r*J r=0 := by rw [←prodD d,div_mul_cancel₀ _ n,l]
  field_simp at h
  rw [prodD d]
  linear_combination 2*r*h

namespace Body
variable {P : Body K} {S : Subring K} {D : UV K → UV K}

structure Along (P : Body K) (S : Subring K) (J : K → K) : Prop extends
    P.Step J 0 0 (-(P.r*P.inertia)) (P.x*P.inertia) where
  base : ∀ a∈S, J a=0

lemma Model.along (M : P.Model S) : ∃ J, P.Along S J := by
  obtain ⟨J,d,h⟩ := M.shift 0 0 (-(P.r*P.inertia)) (P.x*P.inertia)
  exact ⟨J,d,h⟩

namespace Along
variable (h : P.Along S J) (M : P.Model S)
include h

lemma inertia_fixed : J P.inertia=0 := by
  rw [inertia,h.law.add,prodD h.law,prodD h.law,h.dx,h.dy,h.dd,h.dr]
  ring

include M

lemma one (i : Fin 3) : 2*J (P.κ i/P.ρ i)=P.inertia*P.Jξ i*P.attract i := by
  have n := M.good.nr i
  have e := inverse_square_rate h.law n (h.base _ (M.k i))
  rw [←q,M.sq,prodD h.law,h.plus,h.minus] at e
  apply mul_right_cancel₀ (pow_ne_zero 3 n)
  rw [attract,mul_assoc _ (_ / _),div_mul_cancel₀ _ (pow_ne_zero _ n),e,Jξ]
  ring

lemma speed_rate : J P.speed= -P.inertia*P.torque := by
  rw [speed,prodD h.law,two h.law,h.law.add,h.base _ M.h,zero_add,
    potential,tri,h.law.add,h.law.add,torque_eq,tri]
  linear_combination h.one M 0 + h.one M 1 + h.one M 2

lemma w_rate : J P.w= -P.torque := by
  have b : P.w*P.inertia=P.speed := div_mul_cancel₀ _ M.good.ni
  have t := congrArg J b
  rw [prodD h.law,h.inertia_fixed,mul_zero,add_zero,h.speed_rate M] at t
  apply mul_right_cancel₀ M.good.ni
  linear_combination t

end Along

def beta (P : Body K) : K[X] := X^2-C P.w

lemma beta_degree : P.beta.natDegree=2 := by
  simpa [beta,sub_eq_add_neg] using
    (natDegree_quadratic (b:=(0:K)) (c:= -P.w) (one_ne_zero : (1:K)≠0))

lemma Along.beta_deriv (M : P.Model S) (h : P.Along S J) :
    byCoeff h.law P.beta=C P.torque := by
  have d := byCoeff_law h.law
  rw [beta,d.sub,byCoeff_C,pow_two,prodD d,byCoeff_X,h.w_rate M]
  simp

end Body
end
end Three.ZPlane
