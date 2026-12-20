import LineMeanFinal

/-! At zero, identify the constant and linear terms of the principal-part subtraction. -/
namespace Three.LineIdentity
noncomputable section
open ZPlane LogPole LineValue LineTame LineTrial LineAverage LineChart LinePolynomial LineBranch LineMean
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {n : ℕ}
  {P : LineValue.Point K E} {D : E → E} {s z x : E} {i : K →+* E} {a b c U V : K}
  {F : Fin (n+1) → E} {w : ℚ} {j : FieldOf K →+* E}


theorem first (h : Side P D s F b c) (e : avg F = form P.i s a b c (w:K) U V)
    (d : b+c ≠ 0) :
    (b+c)*(U-LineWall.cap a c (w:K))=c*(V+LineWall.cap a c (w:K)-2*c) := by
  obtain ⟨X,k⟩ := h.mean
  let r := LineWall.cap a c (w:K)
  have v := h.localData.vanish
  have n := h.localData.nz
  have t : Value P (1+s) 1 := by simpa using P.one.add v
  have l := t.ne one_ne_zero
  have u := P.S.add_mem (P.constant (2*(a+b))) ((P.const r).div t one_ne_zero).reg
  have y : Reading P (logD D s) s (s*avg F) (2*(b+c)) (V+r) (U-r) := by
    refine read_of_error h.localData k.leading ⟨_,u,?_⟩
    rw [e,form,map_add P.i V r,map_sub P.i U r]
    change s*(P.i (2*(a+b))*s^2+P.i U*s+P.i V+P.i (2*(b+c))/s+P.i r/(1+s)) = _
    field_simp
    ring
  obtain ⟨_,rfl,m⟩ := LineAverage.unique k y
  rw [mul_comm]
  exact (eq_div_iff d).mp m.symm

end
end Three.LineIdentity
