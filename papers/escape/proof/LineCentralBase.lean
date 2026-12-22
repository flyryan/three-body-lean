import LineEulerFinal

/-! Read values in the smaller constant field without any assumption about its algebraic closure. -/
namespace Three.LineCentral
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame LineTrial LineAverage LineChart LinePolynomial LineBranch LineMean LineBalance
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {n : ℕ}
  {P : LineValue.Point K E} {D : E → E} {s z x : E} {i : K →+* E} {a b c t : ℝ} {w : ℚ}
  {U V : K} {F X A : Fin (n+1) → E} {k : ℝ →+* K}


def below (P : LineValue.Point K E) (k : ℝ →+* K) : LineValue.Point ℝ E :=
  ⟨P.S,P.u,P.i.comp k,P.loc,fun x => P.constant (k x)⟩

omit [CharZero K] [CharZero E] in
theorem transfer (v : Value P x (k t)) : Value (below P k) x t := v

omit [CharZero K] [CharZero E] in
theorem subquiet (q : Quiet P D) (k : ℝ →+* K) : Quiet (below P k) D := by
  refine ⟨q.law,fun x hx => transfer ?_⟩
  rw [map_zero]
  exact q.small x hx

omit [CharZero K] [CharZero E] in
theorem central (r : Root a b c t) (k : ℝ →+* K) :
    turn (k a) (k b) (k c) (k t)=0 := by
  simpa only [turn,LineBalance.first,LineBalance.second,Δ,map_neg,map_mul,map_sub,
    map_div₀,map_pow,map_one,map_add,map_zero] using congrArg k r.central

omit [CharZero E] in
theorem pull {q : ℚ} (k : ℝ →+* K)
    (g : slope (k a) (k b) (k c) (k t)*(q:K) =
      LineBalance.first (k a) (k b) (k c) (k t)+3*(w:K)*(k a+k c)/(1+k t)^3) :
    slope a b c t*(q:ℝ) = LineBalance.first a b c t+3*(w:ℝ)*(a+c)/(1+t)^3 := by
  apply k.injective
  simpa only [LineBalance.slope,LineBalance.first,Δ,map_neg,map_mul,map_sub,map_div₀,map_pow,
    map_one,map_add,map_ratCast,map_ofNat] using g

end
end Three.LineCentral
