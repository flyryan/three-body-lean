import TurnConflictBase

/-! Eliminate the higher poles and compare the signed constant contribution. -/
namespace Three.TurnConflict
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder LineBranch LinePolynomial TurnRoots TurnFifth TurnTotal TurnCount
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P P₀ P₁ : LineValue.Point K E} {H D : E → E} {R w z x y : E} {F : Finset E}
  {i : K →+* E} {j : LineChart.FieldOf K →+* E}
  {e γ T S h r a b c d u v l m : K}
  {k : ℝ →+* K} {α : ℝ} {A I J M : ℕ}
open scoped Classical


omit [CharZero K] [CharZero E] in
theorem small (n : A+1=0+J+M) (l : 0<α)
    (r : (A:ℝ)*(α/8)+2*(-2-α/36)= -amount ℝ J M) : M=0 := by
  rw [amount] at r
  by_contra h
  by_cases a₀ : A=0
  · have j : J=0:=by omega
    have m : M=1:=by omega
    rw [a₀,j,m,Nat.cast_zero,Nat.cast_one] at r
    linarith
  have a : (1:ℝ)≤A:= by exact_mod_cast (show 1≤A by omega)
  have m : (1:ℝ)≤M:= by exact_mod_cast (show 1≤M by omega)
  have j : (0:ℝ)≤J:=by positivity
  nlinarith [mul_nonneg (sub_nonneg.mpr a) l.le]

theorem rotating_altitude (s : Counts k α γ 0 S u A I J M) (n : S≠0) : False := by
  obtain rfl:=s.units rfl
  have ord:=s.order
  rw [bend,ite_eq_left rfl] at ord
  obtain rfl:=small s.card s.pos ord
  obtain ⟨j,h⟩:=s.pair rfl
  rw [TurnStart.slope,zero_sub,div_neg,Nat.cast_zero,zero_div] at j
  rw [(TurnFifth.altitude s.mass n).2,polar,zero_sub,div_neg,neg_div,neg_neg] at h
  have c : u*S=1:=by
    rw [← sub_eq_add_neg,sub_eq_zero] at j
    rw [j,div_mul_cancel₀ _ n]
  have g : k α/16+(k α+44)/36=0 := by
    have t : 8/S*S= (8:K):=div_mul_cancel₀ _ n
    linear_combination S*h - ((k α+44)/288)*t - k α/16*c
  have w : α/16+(α+44)/36=0 := by
    apply k.injective
    simpa only [map_mul,map_add,map_div₀,map_ofNat,map_zero] using g
  linarith [s.pos]

end
end Three.TurnConflict
