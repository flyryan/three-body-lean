import LineComplexLinear

/-! The rational reading at this direction forces an additional real mass relation. -/
namespace Three.LineComplex
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame LineTrial LineAverage LineChart LinePolynomial LineBranch LineMean LineBalance
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {n : ℕ}
  {P : LineValue.Point K E} {D : E → E} {s : E} {i : K →+* E} {a b c : ℝ} {w : ℚ}
  {A B R t U V : K} {F X Y : Fin (n+1) → E} {k : ℝ →+* K}


theorem determinant {q w : ℝ} (ha : 0<a) (hb : 0<b)
    (g : constTerm a b w q=0) (h : linTerm a b q=0) :
    3*w*(3*b^2+6*a*b+2*a^2)=(a-2*b)*(b+2*a) := by
  apply mul_left_cancel₀ (show 2*a*(a+b)≠0 by positivity)
  unfold constTerm at g
  unfold linTerm at h
  linear_combination (3*b^2+6*a*b+2*a^2)*g+(7*a*b+8*a^2)*h

theorem symmetric [IsAlgClosed K] (ha : 0<a) (hb : 0<b) (l : 2*b<a)
    (t : Charts i D s) (r : ListEq i D s (k a) (k b) (k a) X Y F)
    (m : avg F=form i s (k a) (k b) (k a) (w:K) U V) :
    3*(w:ℝ)*(3*b^2+6*a*b+2*a^2)=(a-2*b)*(b+2*a) := by
  obtain ⟨x,R,o,p,e,j,h,nr⟩ := direction ha hb l k
  obtain ⟨q,g⟩ := LineEuler.central t r m o p e
  have v := linear o p j h g
  have y : k (constTerm a b (w:ℝ) (q:ℝ)) + k (linTerm a b (q:ℝ))*R=0 := by
    simpa only [constTerm,linTerm,map_add,map_mul,map_sub,map_ofNat,map_ratCast,map_pow] using v
  exact determinant ha hb (independent nr y).1 (independent nr y).2

end
end Three.LineComplex
