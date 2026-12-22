import LineComplexFinal

/-! Translation and scaling of the algebraic second centered moment. -/
namespace Three.LineSpread
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame LineTrial LineAverage LineChart LinePolynomial LineBranch LineMean LineBalance
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {n : ℕ}
  {P : LineValue.Point K E} {D H : E → E} {s z : E} {i : K →+* E} {a b c d e f : K}
  {F X A : Fin (n+1) → E} {j : FieldOf K →+* E}


def spread (F : Fin (n+1) → E) := avg (fun j => (F j-avg F)^2)

omit [CharZero E] in
theorem scale (x : E) (F : Fin (n+1) → E) :
    spread (fun j => x*F j)=x^2*spread F := by
  rw [spread,avg_mul]
  simp_rw [←mul_sub,mul_pow]
  rw [avg_mul,spread]

omit [CharZero E] in
theorem inverse (s : E) (F : Fin (n+1) → E) :
    spread (fun j => F j/s)=s⁻¹^2*spread F := by
  rw [←scale]
  simp_rw [div_eq_mul_inv,mul_comm _ s⁻¹]

theorem translate (y : E) (F : Fin (n+1) → E) :
    spread (fun j => F j-y)=spread F := by
  rw [spread,avg_sub,avg_const,spread]
  simp only [sub_sub_sub_cancel_right]

omit [CharZero K] [CharZero E] in
theorem regular (h : ∀ j, F j ∈ P.S) : spread F ∈ P.S :=
  LineAverage.regular fun j => P.S.pow_mem
    (P.S.sub_mem (h j) (LineAverage.regular h)) _

omit [CharZero K] in
theorem bounded (h : BoundedAt P H z F d) (o : z≠0) : spread F∈P.S := by
  rw [←translate (P.i (2*d)/z)]
  apply regular
  intro j
  rw [←mul_div_cancel_left₀ (F j) o,←sub_div]
  exact (h j).2.1

end
end Three.LineSpread
