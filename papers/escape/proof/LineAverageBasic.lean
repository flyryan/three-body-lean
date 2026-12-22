import LineForceFinal

/-! Linear identities for the mean of a nonempty list over a field. -/
namespace Three.LineAverage
noncomputable section
open ZPlane LogPole LineValue LineTame LineTrial LineBalance
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {n : ℕ}
  {P : LineValue.Point K E} {H : E → E} {z x : E} {a : K}


def avg (F : Fin (n+1) → E) := (∑ i, F i) / ((n:E)+1)

omit [CharZero K] [CharZero E] in
theorem avg_map (i : K →+* E) (F : Fin (n+1) → K) : i (avg F)=avg (fun j => i (F j)) := by
  simp only [avg,map_div₀,map_add,map_one,map_natCast,map_sum]

theorem size (E : Type*) [Field E] [CharZero E] (n : ℕ) : (n:E)+1≠0 := by
  rw [←Nat.cast_succ]
  exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)

theorem avg_const (x : E) : avg (fun _ : Fin (n+1) => x)=x := by
  simp only [avg,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_succ]
  exact mul_div_cancel_left₀ _ (size E n)

theorem sum (F : Fin (n+1) → E) : ∑ i, F i = ((n:E)+1)*avg F :=
  (mul_div_cancel₀ _ (size E n)).symm

omit [CharZero E] in
theorem avg_mul (x : E) (F : Fin (n+1) → E) : avg (fun i => x * F i) = x * avg F := by
  rw [avg,←Finset.mul_sum,mul_div_assoc,avg]

omit [CharZero E] in
theorem avg_div (x : E) (F : Fin (n+1) → E) : avg (fun i => F i / x) = avg F / x := by
  rw [avg,←Finset.sum_div,div_right_comm,avg]

omit [CharZero E] in
theorem avg_add (F G : Fin (n+1) → E) :
    avg (fun i => F i + G i) = avg F + avg G := by
  rw [avg,Finset.sum_add_distrib,add_div,avg,avg]

omit [CharZero E] in
theorem avg_sub (F G : Fin (n+1) → E) :
    avg (fun i => F i - G i) = avg F - avg G := by
  rw [avg,Finset.sum_sub_distrib,sub_div,avg,avg]

end
end Three.LineAverage
