import LineAdjoinDerivative

/-! Pull a shape system back along an injective differential map. -/
namespace Three.LineAdjoin
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineBalance LineAverage
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {s x A B : E} {D T : E → E} {i : K →+* E} {j : FieldOf K →+* E}


omit [CharZero E] [CharZero K] in
theorem pull {L : Type*} [Field L] (h : L →+* E) {U : L → L}
    (d : ∀ y, D (h y)=h (U y)) {z p q f g : L}
    (r : LineValue.System D (h z) (h p) (h q) (h f) (h g)) :
    LineValue.System U z p q f g := by
  have e : h (ratio U z)=ratio D (h z) := by rw [ratio,ratio,d,map_div₀]
  refine ⟨(map_ne_zero h).mp r.gap,h.injective ?_,h.injective ?_,h.injective ?_⟩
  · rw [map_mul,e,r.factor]
  · rw [←d,map_add,map_mul,e,r.first]
  · rw [←d,map_sub,map_mul,map_ofNat,r.second]

omit [CharZero E] [CharZero K] in
theorem transport {L : Type*} [Field L] (h : L →+* E) {U : L → L}
    (d : ∀ y, D (h y)=h (U y)) {z p q a b c t : L}
    (r : LineValue.System D (h z) (h p) (h q)
      (LineBalance.first (h a) (h b) (h c) (h t)) (turn (h a) (h b) (h c) (h t))) :
    LineValue.System U z p q (LineBalance.first a b c t) (turn a b c t) := by
  apply pull h d
  simpa only [LineBalance.first,turn,LineBalance.second,Δ,map_add,map_sub,map_mul,
    map_pow,map_div₀,map_one,map_neg] using r

end
end Three.LineAdjoin
