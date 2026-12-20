import LineEulerRead
import LineIdentityFinal

/-! Every regular Euler direction gives a rational reading of the same mean. -/
namespace Three.LineEuler
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame LineTrial LineAverage LineChart LinePolynomial LineBranch LineMean LineBalance
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {n : ℕ}
  {P : LineValue.Point K E} {D : E → E} {s z x : E} {i : K →+* E} {a b c U V t w : K}
  {F X A : Fin (n+1) → E}


theorem central (l : Charts i D s) (r : ListEq i D s a b c X A F)
    (m : avg F=form i s a b c w U V)
    (o : t≠0) (p : 1+t≠0) (e : turn a b c t=0) :
    ∃ q : ℚ, slope a b c t * (q:K) = LineBalance.first a b c t + 3*w*(a+c)/(1+t)^3 := by
  obtain ⟨P,rfl,u⟩ := l.place t
  obtain ⟨q,_,h⟩ := at_place l r m u o p e
  exact ⟨avg q,h⟩

theorem all_roots [IsAlgClosed K] {j : FieldOf K →+* E}
    (r : ListEq i D s a b c X A F) (l : Charts i D s) (h : Weights a b c)
    (m : Param i s j) (v : avg F∈j.fieldRange) :
    ∃ (w : ℚ) (U V : K), Ends i D s a b c F w ∧
      avg F=form i s a b c (w:K) U V ∧ LineWall.Means a b c (w:K) U V ∧
      ∀ t : K, t≠0 → 1+t≠0 → turn a b c t=0 →
        ∃ q : ℚ, slope a b c t * (q:K) =
          LineBalance.first a b c t + 3*(w:K)*(a+c)/(1+t)^3 := by
  obtain ⟨w,U,V,k,b,g⟩ := LineIdentity.simultaneous r l h m v
  exact ⟨w,U,V,k,b,g,fun _ y z j => central l r b y z j⟩

end
end Three.LineEuler
