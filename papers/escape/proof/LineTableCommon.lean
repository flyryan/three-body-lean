import LineSpreadFinal

/-! Recover the equation and the two moment sums before specifying a binary chart. -/
namespace Three.LineTable
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame LineTrial LineAverage LineChart LinePolynomial LineBranch LineMean LineBalance
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {n : ℕ}
  {P : LineValue.Point K E} {D H : E → E} {s z : E} {i : K →+* E} {a b c d e f : K}
  {F X A : Fin (n+1) → E} {j : FieldOf K →+* E}


omit [CharZero E] in
theorem clear {L C Q : E} (W : E) (h : LineBinary.op H C Q L=0) :
    LineWall.cleared H W (2*W^2*C) (2*W^3*Q) L := by
  unfold LineWall.cleared
  unfold LineBinary.op at h
  linear_combination 2*W^4*h

theorem table {W p q mu : E} {r : K}
    (site : LineTame.Data P H z) (b : BoundedAt P H z F r)
    (u : ∀ k, LineWall.cleared H W p q (z*F k))
    (m : z*avg F=mu) (v : LineSpread.spread F=P.i d+P.i e*z+P.i f*z^2) :
    LineWall.Table P H z (fun k => z*F k) W p q (P.i (2*r)) mu d e f := by
  refine ⟨site.site,fun k => (b k).2.1,fun k => (b k).2.2,u,?_,LineSpread.sums m v⟩
  rw [LineAverage.sum,avg_mul,m]

end
end Three.LineTable
