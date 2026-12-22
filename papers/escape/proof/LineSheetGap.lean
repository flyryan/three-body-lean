import LineWedgeFinal

/-! No algebraic first gap over the shape field at any positive triple. -/
namespace Three.LineSheet
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineBalance LineAverage
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {a b c : ℝ} {k : ℝ →+* K} {s x A B : E} {D : E → E} {i : K →+* E}


theorem transcendental [IsAlgClosed K] [IsAlgClosed E] {j : FieldOf K →+* E}
    (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (m : Param i s j) (l : Law D) (d : D s=1) (f : ∀ c, D (i c)=0)
    (r : LineValue.System D x A B (LineBalance.first (i (k a)) (i (k b)) (i (k c)) s)
      (turn (i (k a)) (i (k b)) (i (k c)) s)) :
    ¬ AlgebraicOver j.fieldRange.subtype x := by
  rintro ⟨p,n,e⟩
  have y : IsAlgebraic j.fieldRange x := ⟨p,n,by rw [aeval_def];exact e⟩
  obtain ⟨S,u,v,h⟩ := LineAdjoin.split y
  have w := LineCentral.positive ha hb hc k
  have z := LineWedge.pair m l d f w.bc w.all r S h
  exact LineAdjoin.impossible ha hb hc m l d f r S h z.1 z.2

end
end Three.LineSheet
