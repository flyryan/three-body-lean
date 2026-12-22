import TurnConflictData

/-! The base case has only units at infinity, incompatible with the reciprocal coefficient. -/
namespace Three.TurnConflict
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder LineBranch LinePolynomial TurnRoots TurnFifth TurnTotal TurnCount
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P P₀ P₁ : LineValue.Point K E} {H D : E → E} {R w z x y : E} {F : Finset E}
  {i : K →+* E} {j : LineChart.FieldOf K →+* E}
  {e γ T S h r a b c d u v l m : K}
  {k : ℝ →+* K} {α : ℝ} {A I J M : ℕ}
open scoped Classical


theorem rotating_base (s : Counts k α γ T 0 u A I J M) (n : T≠0) : False := by
  obtain rfl:=s.large n
  obtain ⟨j,h⟩:=s.pair rfl
  obtain ⟨coef,term⟩:=TurnFifth.base s.mass n
  rw [TurnStart.slope,sub_zero] at j
  rw [term,polar,sub_zero] at h
  have c : u*T+1=I:=by
    have l:=congrArg (fun q=>q*T) j
    simpa [add_mul,div_mul_cancel₀ _ n,inv_mul_cancel₀ n] using l
  have g : k α/16*((I:K)-1)-(k α+8)/36=0 := by
    rw [←c,add_sub_cancel_right]
    have t : -8/T*T= -(8:K):=div_mul_cancel₀ _ n
    linear_combination T*h - ((k α+8)/288)*t
  have w : α/16*((I:ℝ)-1)-(α+8)/36=0 := by
    apply k.injective
    simpa only [map_mul,map_add,map_sub,map_div₀,map_natCast,map_ofNat,map_one,map_zero] using g
  have k₁:=s.order
  rw [bend,ite_eq_right n] at k₁
  have zero:=s.simple rfl (balance s.card s.pos k₁ w)
  rw [coef,polar,sub_zero] at zero
  have nn : k α+8≠0:=by
    have l : k (α+8)≠0:=(map_ne_zero_iff _ k.injective).mpr (by have:=s.pos;positivity)
    simpa [map_ofNat] using l
  exact mul_ne_zero (div_ne_zero (by norm_num) n)
    (div_ne_zero (neg_ne_zero.mpr nn) (by norm_num)) zero

end
end Three.TurnConflict
