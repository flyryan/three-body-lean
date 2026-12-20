import LineAverageBasic

/-! Taking values, regularity and derivatives commutes with the finite means. -/
namespace Three.LineAverage
noncomputable section
open ZPlane LogPole LineValue LineTame LineTrial LineBalance
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {n : ℕ}
  {P : LineValue.Point K E} {H : E → E} {z x : E} {a : K}


variable {F : Fin (n+1) → E} {X : Fin (n+1) → K}

omit [CharZero E] in
theorem values (h : ∀ i, Value P (F i) (X i)) : Value P (avg F) (avg X) := by
  have e (A : Finset (Fin (n+1))) :
      Value P (∑ i∈A, F i) (∑ i∈A, X i) := by
    induction A using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact P.zero
    | @insert a s k w => rw [Finset.sum_insert k,Finset.sum_insert k]; exact (h a).add w
  exact (e _).div ((P.nat n).add P.one) (size K n)

omit [CharZero K] [CharZero E] in
theorem regular (h : ∀ i, F i ∈ P.S) : avg F ∈ P.S := by
  rw [avg,div_eq_mul_inv]
  exact P.S.mul_mem (P.S.sum_mem fun i _ => h i) (P.loc.ints n)

theorem derive (d : Law H) (F : Fin (n+1) → E) :
    H (avg F)=avg (fun j => H (F j)) := by
  have e (A : Finset (Fin (n+1))) :
      H (∑ i∈A, F i) = ∑ i∈A, H (F i) := by
    induction A using Finset.induction_on with
    | empty => simp only [Finset.sum_empty,d.zero]
    | @insert a s k w => rw [Finset.sum_insert k,Finset.sum_insert k,d.add,w]
  rw [avg,avg,div_eq_mul_inv,div_eq_mul_inv,prodD d,e,LineResidue.inv d (size E n),
    d.add,LineWall.numeral d,d.one]
  ring

theorem coeff (d : Law H) (F : Fin (n+1) → E) :
    LineTrial.coefficient H z (avg F) = avg (fun j => LineTrial.coefficient H z (F j)) := by
  unfold LineTrial.coefficient
  rw [derive d,derive d,avg_div,avg_sub,avg_mul]

end
end Three.LineAverage
