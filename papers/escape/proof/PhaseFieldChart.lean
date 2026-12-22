import PhasePowerFinal

/-! Polynomial action of the rescaled time derivative on a free velocity parameter. -/
namespace Three.PhaseField
noncomputable section
open ZPlane LogPole LinePole LinePolynomial LineChart Polynomial
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {i : K →+* E} {j : LineChart.FieldOf K →+* E} {D : K → K} {F : E → E}
  {p q : K[X]} {x z w u v : E} {a b c r : K}


def Even (i : K →+* E) (x t : E) : Prop := ∃ a b : K, t=i a+i b*x^2

structure Flow (i : K →+* E) (j : FieldOf K →+* E) (x : E) (F : E → E) : Prop where
  par : Param i x j
  law : Law F
  coeff : ∀ r : K, Even i x (F (i r))
  speed : ∃ a : K, F x=i a*x

def Transverse (i : K →+* E) (j : FieldOf K →+* E) (x : E) (F : E → E) : Prop :=
  ∀ r : K, r≠0 → ∃ q : K[X], polyMap j q=F (x-i r) ∧ q.eval r≠0

omit [CharZero K] [CharZero E] in
theorem inj (j : FieldOf K →+* E) : Function.Injective (polyMap j) :=
  j.injective.comp (IsFractionRing.injective _ _)

omit [CharZero K] [CharZero E] in
theorem even_poly (m : Param i x j) (h : Even i x z) :
    z∈(polyMap j).range := by
  obtain ⟨a,b,rfl⟩:=h
  exact ⟨C a+C b*X^2,by rw [map_add,map_mul,map_pow,m.const,m.const,m.X]⟩

omit [CharZero K] [CharZero E] in
theorem Flow.poly (m : Flow i j x F) (p : K[X]) : F (polyMap j p)∈(polyMap j).range := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [m.par.const]
    exact even_poly m.par (m.coeff a)
  | add p q hp hq =>
    rw [map_add,m.law.add]
    exact (polyMap j).range.add_mem hp hq
  | monomial n a ih =>
    obtain ⟨b,h⟩:=m.speed
    have g : F (polyMap j X)∈(polyMap j).range:=by
      exact ⟨C b*X,by rw [map_mul,m.par.const,m.par.X,h]⟩
    rw [pow_succ,←mul_assoc,map_mul,prodD m.law]
    exact (polyMap j).range.add_mem ((polyMap j).range.mul_mem ih ⟨_,rfl⟩)
      ((polyMap j).range.mul_mem ⟨_,rfl⟩ g)

end
end Three.PhaseField
