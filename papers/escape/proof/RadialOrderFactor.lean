import ObliqueFinal

/-! The radial energy quadratic is irreducible for each constant angular difference. -/
namespace Three.RadialOrder
noncomputable section
open ZPlane ZPlane.Body Charted Polynomial ZPlane.UV
variable {K : Type*} [Field K] {P : Body K} {w : K} {S : Subring K} {J : K → K}
    {D : UV K → UV K} {p f : UV K}


def quadratic (P : Body K) (w : K) : K[X] := X^2+C (w/P.inertia)*X-C P.w

lemma degree (P : Body K) (w : K) : (quadratic P w).natDegree=2 := by
  simpa [quadratic,sub_eq_add_neg] using
    (natDegree_quadratic (b:=w/P.inertia) (c:= -P.w) (one_ne_zero : (1:K)≠0))

variable {k : Type*} [Field k] [CharZero K] {ι : k →+* K}
    (M : P.Model ι.range) (u : w∈ι.range)
include M u

theorem prime : Prime (quadratic P w) := by
  apply Irreducible.prime
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [degree];decide
  intro z e
  change eval z (quadratic P w)=0 at e
  rw [quadratic,eval_sub,eval_add,eval_pow,eval_mul,eval_X,eval_C,eval_C] at e
  apply Divisor.no_radial M u z
  rw [←M.good.energy]
  linear_combination P.inertia*e - z*(div_mul_cancel₀ w M.good.ni)

omit [CharZero K] in
lemma derivative (h : P.Along ι.range J) :
    byCoeff h.law (quadratic P w)=C P.torque := by
  have b : J (w/P.inertia)=0 := by
    exact Primitive.quotient h.law M.good.ni h.inertia_fixed
      (by rw [h.base _ u,zero_mul])
  have d := byCoeff_law h.law
  rw [quadratic,d.sub,d.add,pow_two,prodD d,prodD d,byCoeff_C,byCoeff_C,
    byCoeff_X,h.w_rate M,b]
  simp

end
end Three.RadialOrder
