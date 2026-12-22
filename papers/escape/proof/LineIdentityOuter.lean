import LineIdentityBack

/-! The third reading detects the same exceptional fraction that sets the principal part. -/
namespace Three.LineIdentity
noncomputable section
open ZPlane LogPole LineValue LineTame LineTrial LineAverage LineChart LinePolynomial LineBranch LineMean
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {n : ℕ}
  {P : LineValue.Point K E} {D : E → E} {s z x : E} {i : K →+* E} {a b c U V : K}
  {F : Fin (n+1) → E} {w : ℚ} {j : FieldOf K →+* E}


theorem outer (h : Far P D s F a b c w) (e : avg F = form P.i s a b c (w:K) U V)
    (d : a+c≠0) :
    (a+c)*(-4*(a+b)+U-2*(b+c)+4*b)+c*(2*(a-c)-U+V+2*c) =
      3*(w:K)*(5*b*(a+c)+c^2)/2 := by
  obtain ⟨X,k⟩ := h.mean
  have v := h.localData.vanish
  have n := h.localData.nz
  have t : Value P s (-1) := by simpa using v.sub P.one
  have l := t.ne (by simp)
  have u := P.S.add_mem (P.constant (2*(a+b))) ((P.const (2*(b+c))).div t (by simp)).reg
  have y : Reading P (logD D (1+s)) (1+s) ((1+s)*avg F) (LineWall.cap a c (w:K))
      (2*(a-c)-U+V) (-4*(a+b)+U-2*(b+c)) := by
    refine read_of_error h.localData k.leading ⟨_,u,?_⟩
    rw [e,form]
    simp only [map_add,map_sub,map_mul,map_ofNat,map_neg]
    field_simp
    ring
  obtain ⟨_,rfl,m⟩ := LineAverage.unique k y
  unfold term at m
  field_simp at m ⊢
  linear_combination -m

end
end Three.LineIdentity
