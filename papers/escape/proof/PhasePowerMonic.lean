import TurnRadialFinal

/-! An algebraic angular factor would yield a logarithmic derivative in the base field. -/
namespace Three.PhasePower
noncomputable section
open ZPlane LogPole LinePole LinePolynomial LineChart Polynomial
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {i : K →+* E} {j : LineChart.FieldOf K →+* E} {D : K → K} {F : E → E}
  {p q : K[X]} {x z w u v : E} {a b c r : K}


def test (d : Law D) (a : K) (p : K[X]) :=
  byCoeff d p+C a*(X*derivative p)-C (p.natDegree*a)*p

omit [CharZero K] [CharZero E] in
lemma entry (d : Law D) (a : K) (p : K[X]) (m : ℕ) :
    (test d a p).coeff m=D (p.coeff m)+a*(m*p.coeff m)-p.natDegree*a*p.coeff m := by
  rw [test,coeff_sub,coeff_add,byCoeff_at,coeff_C_mul,coeff_C_mul,LineMinimal.slope]

omit [CharZero K] [CharZero E] in
theorem vanish (l : Law F) (d : Law D) (h : ∀ t,F (i t)=i (D t))
    (s : F z=i a*z) (g : LineMinimal.Least i z p) : test d a p=0 := by
  have t:=TurnBase.chain d l h z p
  rw [g.root,l.zero,s] at t
  have e : eval₂ i z (test d a p)=0:=by
    rw [test,eval₂_sub,eval₂_add,eval₂_mul,eval₂_C,eval₂_mul,eval₂_X,
      eval₂_mul,eval₂_C,g.root,mul_zero,sub_zero]
    linear_combination -t
  by_contra n
  apply leadingCoeff_ne_zero.mpr n
  rw [leadingCoeff,entry]
  rcases (g.minimal _ n e).eq_or_lt with u|u
  · rw [←u,coeff_natDegree,g.monic.leadingCoeff,d.one]
    ring
  rw [coeff_eq_zero_of_natDegree_lt u,d.zero]
  ring

end
end Three.PhasePower
