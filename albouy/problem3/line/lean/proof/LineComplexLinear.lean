import LineComplexFactor

/-! Reduction of the Euler reading modulo the symmetric quartic. -/
namespace Three.LineComplex
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame LineTrial LineAverage LineChart LinePolynomial LineBranch LineMean LineBalance
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {n : ℕ}
  {P : LineValue.Point K E} {D : E → E} {s : E} {i : K →+* E} {a b c : ℝ} {w : ℚ}
  {A B R t U V : K} {F X Y : Fin (n+1) → E} {k : ℝ →+* K}


def constTerm (A B W q : K) := 6*A*W*(A+B)-A*B-2*A^2-q*(7*A*B+8*A^2)
def linTerm (A B q : K) := B*(B+2*A)+q*(3*B^2+6*A*B+2*A^2)
def remTerm (A B q t : K) := (A+B)*(q+1)*t^2-A*(q+1)*t+2*(A+B)*q

omit [CharZero K] in
theorem division (A B W q : K) (o : t≠0) (p : 1+t≠0) :
    (1+t)^3*(A+B)*(LineBalance.first A B A t + 3*W*(A+A)/(1+t)^3 -
        slope A B A t*q) - (constTerm A B W q + linTerm A B q*((1+t)^2/t)) =
      -remTerm A B q t * quartic A B t / t^3 := by
  unfold LineBalance.first LineBalance.slope Δ constTerm linTerm remTerm quartic
  field_simp
  ring

omit [CharZero K] in
theorem linear {W q : K} (o : t≠0) (p : 1+t≠0) (e : quartic A B t=0)
    (h : (1+t)^2=t*R)
    (j : slope A B A t*q = LineBalance.first A B A t + 3*W*(A+A)/(1+t)^3) :
    constTerm A B W q + linTerm A B q*R=0 := by
  have v := division A B W q o p
  rw [←j,sub_self,mul_zero,h,mul_div_cancel_left₀ _ o,e,mul_zero,zero_div,zero_sub,neg_eq_zero] at v
  exact v

omit [CharZero K] in
theorem independent {d f : ℝ} (n : ∀ x : ℝ, R≠k x) (e : k d+k f*R=0) :
    d=0 ∧ f=0 := by
  have g : f=0 := by
    by_contra h
    apply n (-d/f)
    rw [map_div₀,map_neg,eq_div_iff ((map_ne_zero k).mpr h)]
    linear_combination e
  rw [g,map_zero,zero_mul,add_zero] at e
  exact ⟨(map_eq_zero k).mp e,g⟩

end
end Three.LineComplex
