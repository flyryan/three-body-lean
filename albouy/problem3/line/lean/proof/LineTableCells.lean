import LineTableOuter

/-! Produce all local table hypotheses from one list of equations and its moments. -/
namespace Three.LineTable
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame LineTrial LineAverage LineChart LinePolynomial LineBranch LineMean LineBalance
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {n : ℕ}
  {P : LineValue.Point K E} {D H : E → E} {s z : E} {i : K →+* E} {a b c d e f : K}
  {F X A : Fin (n+1) → E} {j : FieldOf K →+* E}


theorem adjacent (l : Law D) (h : D s=1) (p : 1+s≠0)
    (r : ListEq P.i D s a b c X A F) (t : Side P D s F b c)
    (m : avg F=form P.i s a b c 0 (4*(a+c)) (2*(a+c)))
    (v : LineSpread.spread F=P.i d+P.i e*s+P.i f*s^2) :
    LineWall.Near P (logD D s) s (fun k => s*F k) a b c d e f := by
  have o := t.localData.nz
  have u := LineForce.fixed t.localData
  have g := side (P.i a) (P.i b) (P.i c) o p
  unfold LineWall.Near
  rw [g.1,g.2,show 2*(P.i b+P.i c)=P.i (2*(b+c)) by rw [map_mul,map_ofNat,map_add]]
  exact table t.localData t.bound
    (fun k => clear _ (LineForce.scaled l h o p (u a) (u b) (u c) h (r k)))
    (near_mean o p m) v

theorem combined (l : Law D) (h : D s=1) (o : s≠0)
    (r : ListEq P.i D s a b c X A F) (t : Far P D s F a b c 0)
    (m : avg F=form P.i s a b c 0 (4*(a+c)) (2*(a+c)))
    (v : LineSpread.spread F=P.i d+P.i e*s+P.i f*s^2) :
    LineWall.Outer P (logD D (1+s)) (1+s) (fun k => (1+s)*F k) a b c
      (d-e+f) (e-2*f) f := by
  have p := t.localData.nz
  have u := LineForce.fixed t.localData
  have dz : D (1+s)=1 := by rw [l.add,l.one,h,zero_add]
  have g := far (P.i a) (P.i b) (P.i c) o p
  unfold LineWall.Outer
  rw [g.1,g.2,show 2*(P.i a+P.i c)=P.i (2*(a+c)) by rw [map_mul,map_ofNat,map_add]]
  exact table t.localData (t.bound rfl)
    (fun k => clear _ (LineForce.scaled l h o p (u a) (u b) (u c) dz (r k)))
    (far_mean o p m) (LineSpread.outer v)

end
end Three.LineTable
