import TurnMetricZero

/-! Zero kinetic factor forces algebraicity without dividing by the angular term. -/
namespace Three.TurnMetric
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder LineBranch LinePolynomial LineAdjoin
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P P₀ P₁ : LineValue.Point K E} {H D : E → E} {R w z x y : E} {F : Finset E}
  {i : K →+* E} {j : LineChart.FieldOf K →+* E}
  {e γ T S h r a b c d u v l m : K}
  {β : E} {q : ℚ}


open Polynomial

omit [CharZero K] [CharZero E] in
theorem quadratic {A B C₀ : E} (V : Subfield E)
    (a : A∈V) (b : B∈V) (c : C₀∈V) (n : B≠0) (h : A+B*w-C₀*w^2=0) :
    AlgebraicOver V.subtype w := by
  let p : Polynomial V := C ⟨A,a⟩+C ⟨B,b⟩*X-C ⟨C₀,c⟩*X^2
  refine ⟨p,?_,?_⟩
  · intro z
    have k:=congrArg (fun p : Polynomial V=>p.coeff 1) z
    have t : (⟨B,b⟩:V)=0:=by
      simpa [p,coeff_C_mul_X_pow,coeff_C_mul,coeff_X_pow] using k
    exact n (congrArg V.subtype t)
  · simp only [p,eval₂_sub,eval₂_add,eval₂_mul,eval₂_C,eval₂_pow,eval₂_X]
    exact h

omit [CharZero K] in
theorem algebraic (m : Param i R j) (l : Law D) (d : D R=1) (y : γ≠0)
    (f : ∀ c,D (i c)=0) (v : balance R w (i e) (i γ) (i T) (i S) (i h)=0) :
    AlgebraicOver j.fieldRange.subtype w := by
  have fixed (x : K) : i x∈j.fieldRange:=⟨_,m.base x⟩
  have z : R∈j.fieldRange:=⟨_,m.var⟩
  have t : (2:E)*i γ∈j.fieldRange:=j.fieldRange.mul_mem (by simp) (fixed γ)
  have b : R+i e≠0:=by
    intro k
    have a:=congrArg D k
    rw [l.add,d,f,add_zero,l.zero] at a
    exact one_ne_zero a
  have c : cost (i γ) (i T) (i S) R∈j.fieldRange:=
    j.fieldRange.add_mem (j.fieldRange.mul_mem (fixed _) (fixed _))
      (j.fieldRange.div_mem (fixed _) (j.fieldRange.sub_mem
        (j.fieldRange.pow_mem z 2) j.fieldRange.one_mem))
  exact quadratic (w:=w) j.fieldRange
    (j.fieldRange.mul_mem t (j.fieldRange.mul_mem z (fixed h)))
    (j.fieldRange.mul_mem t (j.fieldRange.add_mem z (fixed e)))
    (j.fieldRange.mul_mem z c) (mul_ne_zero (mul_ne_zero two_ne_zero ((map_ne_zero i).mpr y)) b)
    (by rw [balance] at v;linear_combination v)

end
end Three.TurnMetric
