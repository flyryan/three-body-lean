import TurnModelInfinity

/-! Force the remaining numerator to have only a possible cubic term. -/
namespace Three.TurnModel
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder LineBranch LinePolynomial TurnFinite TurnLocal TurnEnd TurnJet
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P P₀ P₁ : LineValue.Point K E} {H D : E → E} {R w z x y : E} {F : Finset E}
  {i : K →+* E} {j : LineChart.FieldOf K →+* E}
  {e γ T S h r a b c d u v l m : K}
  {p : E} {C : K}


omit [CharZero K] [CharZero E] in
theorem finite (t : Off P.i R (TurnFinite.clear R p)) (g : Data P H R)
    (k : Log P H R p a b) (l : K) :
    FiniteAt P.i R (gap P.i R p a b l) := by
  intro r
  by_cases h : r=0
  · subst r
    exact ⟨P,rfl,g.vanish,(origin g k l).reg⟩
  obtain ⟨Q,e,s,j⟩:=t r h
  have f : model Q.i R a b l∈Q.S:=by
    have n : (8:E)∈Q.S:=by simp
    exact Q.S.add_mem (Q.S.add_mem (Q.S.mul_mem n (Q.constant _))
      (Q.S.mul_mem (Q.S.mul_mem n (Q.S.sub_mem (Q.constant _) (Q.constant _)))
        (s.pow 2).reg)) (Q.S.mul_mem (Q.constant _) (s.pow 5).reg)
  refine ⟨Q,e,s,?_⟩
  rw [←e,gap,div_eq_mul_inv]
  exact Q.S.mul_mem (Q.S.sub_mem j f) ((s.pow 2).unit (pow_ne_zero 2 h))

omit [CharZero K] [CharZero E] in
theorem linear [IsAlgClosed K] (s : Param P.i R j) (k : p∈j.fieldRange)
    (t : Off P.i R (TurnFinite.clear R p)) (g : Data P H R) (y : Log P H R p a b)
    (e : P₁.i=P.i) (v : Value P₁ R⁻¹ 0) (r : Rate P₁ R⁻¹ p l) :
    ∃ c, TurnFinite.clear R p=model P.i R a b l+P.i c*R^3 := by
  have h:=infinity g.nz v r a b
  rw [e] at h
  obtain ⟨c,d,f⟩:=s.leading g.nz e v (polynomial s k a b l) (finite t g y l) h
  have j:=origin g y l
  rw [f,map_zero,zero_mul,zero_add] at j
  have z : d=0:=by
    have u:=((P.const c).mul g.vanish).add (P.const d)
    simpa using u.unique j
  rw [z,map_zero,zero_mul,zero_add,add_zero] at f
  unfold gap at f
  rw [div_eq_iff (pow_ne_zero 2 g.nz)] at f
  exact ⟨c,by linear_combination f⟩

end
end Three.TurnModel
