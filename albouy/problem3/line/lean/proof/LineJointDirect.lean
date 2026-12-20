import LineJointBalance

/-! Build both numerical readings without invoking the nonreal or second moment obstruction. -/
namespace Three.LineJoint
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineBalance LineAverage LineMean
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {n : ℕ}
  {a b c t : ℝ} {k : ℝ →+* K} {s x A B : E} {D : E → E}
  {i : K →+* E} {j : FieldOf K →+* E} {F X Y : Fin (n+1) → E}


theorem with_list [IsAlgClosed K]
    (l : Charts i D s) (r : ListEq i D s (k a) (k b) (k c) X Y F)
    (m : Param i s j) (v : avg F∈j.fieldRange) (g : Root a b c t) :
    Both a b c t := by
  obtain ⟨w,U,V,p,e,_⟩ := LineIdentity.simultaneous r l (LineCentral.positive g.left g.middle g.right k) m v
  obtain ⟨Q,_,h⟩ := p.far
  obtain ⟨P,rfl,u⟩ := l.place (k t)
  obtain ⟨q,bnd,y⟩ := LineCentral.low l r e g u
  exact clear (fun j => (bnd j).2) h.nonneg h.atMost y

theorem finite [IsAlgClosed K] {R : Type*} [Field R] [Algebra R E]
    [FiniteDimensional R E] [IsGalois R E]
    (base : LineConjugates.Base R j) (m : Param i s j) (l : Law D) (d : D s=1)
    (f : ∀ c, D (i c)=0)
    (r : LineValue.System D x A B (LineBalance.first (i (k a)) (i (k b)) (i (k c)) s)
      (turn (i (k a)) (i (k b)) (i (k c)) s)) (g : Root a b c t) : Both a b c t := by
  obtain ⟨n,X,Y,F,r,u,_⟩ := LineConjugates.produce base m l d f r
  exact with_list (LinePlaces.charts m base.finite l d f) r m u g

end
end Three.LineJoint
