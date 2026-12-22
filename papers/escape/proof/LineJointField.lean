import LineJointDirect

/-! An algebraic first gap forces simultaneous balances at every positive Euler shape. -/
namespace Three.LineJoint
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineBalance LineAverage LineMean
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {n : ℕ}
  {a b c t : ℝ} {k : ℝ →+* K} {s x A B : E} {D : E → E}
  {i : K →+* E} {j : FieldOf K →+* E} {F X Y : Fin (n+1) → E}


theorem required [IsAlgClosed K] [IsAlgClosed E]
    (m : Param i s j) (l : Law D) (d : D s=1) (f : ∀ c, D (i c)=0)
    (r : LineValue.System D x A B (LineBalance.first (i (k a)) (i (k b)) (i (k c)) s)
      (turn (i (k a)) (i (k b)) (i (k c)) s))
    (u : AlgebraicOver j.fieldRange.subtype x) (g : Root a b c t) : Both a b c t := by
  obtain ⟨p,n,e⟩ := u
  have y : IsAlgebraic j.fieldRange x := ⟨p,n,by rw [aeval_def];exact e⟩
  obtain ⟨S,small,normal,h⟩ := LineAdjoin.split y
  have w := LineCentral.positive g.left g.middle g.right k
  obtain ⟨v,j₁⟩ := LineWedge.pair m l d f w.bc w.all r S h
  obtain ⟨U,g₁,h₁,o,t₁⟩ := LineAdjoin.restrict S m l d f
  refine finite (k:=k) (x:=⟨x,h⟩) (A:=⟨A,v⟩) (B:=⟨B,j₁⟩)
    (LineAdjoin.base S) (LineAdjoin.parameter S) g₁ h₁ o ?_ g
  apply LineAdjoin.transport (LineAdjoin.embedding S) t₁
  simp only [RingHom.comp_apply,LineAdjoin.constant_eq S m,LineAdjoin.coordinate_eq S m]
  exact r

end
end Three.LineJoint
