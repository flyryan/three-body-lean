import TurnMetricQuadratic

/-! Transfer only the two vanishing coefficients to the smaller field. -/
namespace Three.TurnMetric
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder LineBranch LinePolynomial LineAdjoin
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P P₀ P₁ : LineValue.Point K E} {H D : E → E} {R w z x y : E} {F : Finset E}
  {i : K →+* E} {j : LineChart.FieldOf K →+* E}
  {e γ T S h r a b c d u v l m : K}
  {β : E} {q : ℚ}


theorem small_field (c : Charts i D R)
    (n : w≠0) (g : γ-1≠0) (y : γ≠0) (a : e≠0)
    (m : metric (i γ) R (sizeRate D R w)=0)
    (v : balance R w (i e) (i γ) (i T) (i S) (i h)=0) : False := by
  obtain ⟨P,rfl,z₀⟩:=c.place 0
  simp only [map_zero,sub_zero] at z₀
  exact contradiction z₀ n g y a m v

theorem nonsingular [IsAlgClosed K] [IsAlgClosed E] (f : ∀ c,D (i c)=0)
    (g : γ-1≠0) (y : γ≠0) (a : e≠0)
    (s : TurnShape.System D R w β (i e) (i γ) (i T) (i S) (i h)) :
    metric (i γ) R (sizeRate D R w)≠0 := by
  intro b
  have v:=cleared s b
  obtain ⟨j,m⟩:=LinePlaces.variable_map s.law s.step f
  obtain ⟨q,nq,z⟩:=algebraic m s.law s.step y f v
  have yw : IsAlgebraic j.fieldRange w := ⟨q,nq,by rw [Polynomial.aeval_def];exact z⟩
  obtain ⟨A,r,_,w₀⟩:=LineAdjoin.split yw
  obtain ⟨U,u,d,j₀,c⟩:=LineAdjoin.restrict A m s.law s.step f
  have l:=LinePlaces.charts (parameter A) (base A).finite u d j₀
  refine small_field (T:=T) (S:=S) (h:=h) (w:=(⟨w,w₀⟩:A)) l ?_ g y a ?_ ?_
  · exact (map_ne_zero (embedding A)).mp s.nw
  · apply (embedding A).injective
    simp only [metric,sizeRate,N,map_mul,map_add,map_sub,map_pow,map_div₀,map_zero,
      map_one,map_ofNat,←c,RingHom.comp_apply,constant_eq A m,coordinate_eq A m]
    exact b
  · apply (embedding A).injective
    simp only [balance,cost,N,map_mul,map_add,map_sub,map_pow,map_div₀,map_zero,
      map_one,map_ofNat,RingHom.comp_apply,constant_eq A m,coordinate_eq A m]
    exact v

end
end Three.TurnMetric
